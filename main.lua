-- ============================================================
--  GLYPH LAB — бесконечная карта жизни
--  GPU 8-image, чанки C×C, гало выводится из скорости
-- ============================================================
--  ВЫВОД ГАЛО (единственная формула, подгоночных чисел нет)
--
--    r = CA_SPEED    радиус окрестности Мура, клеток за шаг
--    C = CHUNK_SIZE  сторона чанка, клеток
--    S               шагов между двумя обновлениями карты живости
--    R               радиус гало, колец чанков
--
--  За S шагов фронт жизни уходит не дальше S*r клеток (метрика Чебышёва).
--  Гало в R колец даёт запас R*C клеток даже когда живая клетка стоит
--  на самом краю своего чанка. Точное условие корректности:
--
--        S * r  <=  R * C
--        R(S) = max(1, ceil(S*r / C))      R=1 нужен уже для самого B3/S23
--        S_max(R) = floor(R*C / r)
--
--  Шагов за кадр: S = ceil(stepsPerSec / hz), hz — частота развёртки.
--  Карта живости может обновляться реже кадра ровно до исчерпания S_max(R).
--
--  БЮДЖЕТ ШАГОВ НЕ ВЫВОДИТСЯ ИЗ «ЦЕНЫ ШАГА»:
--  в блоке есть постоянная часть (readback, привязки FBO, синхронизация),
--  и деление её на S при S=1 завышает цену шага в разы — контроллер
--  залипает на одном шаге за кадр. Поэтому бюджет регулируется по факту
--  занятого времени: пропорциональный откат при перегрузе и рост на
--  измеренную долю свободного времени при недогрузе.
-- ============================================================

-- ---- фундаментальные величины предметной области ----
local CHUNK_SIZE = 256
local CA_SPEED   = 1                                  -- клеток за шаг
local REDUCE     = math.floor(math.sqrt(CHUNK_SIZE))  -- равный фан-ин двух проходов редукции
assert(CHUNK_SIZE % REDUCE == 0, "CHUNK_SIZE должен быть полным квадратом")

-- ---- вид ----
local BASE_CELL_PX = 12
local MIN_ZOOM     = 0.05
local MAX_ZOOM     = 10
local PAN_SPEED    = 600
local WHEEL_FACTOR = 1.15
local SPEED_KEY_FACTOR = 1.25

local function haloForSteps(steps)
    return math.max(1, math.ceil(steps * CA_SPEED / CHUNK_SIZE))
end
local function haloBudget(R)
    return math.floor(R * CHUNK_SIZE / CA_SPEED)
end

local chunks = {}
local activeList = {}
local emptyTex, presenceAtlas
local atlasW = 64
local logicShader, renderShader, reduceShader, collapseShader

local cam = {x = 0, y = 0, zoom = 1}
local isPaused    = false
local updateTimer = 0
local gameFont
local panning     = false
local fontSize    = 20

local haloChunks  = 0
local fieldDirty  = true
local liveChanged = false
local stepsSincePresence = 0

-- ---- скорость ----
local SPEED_MIN   = 1
local SPEED_MAX   = 10000
local stepsPerSec = 20
local actualSpeed = 0
local stepBudget  = 1
local lastSteps   = 0
local frameSteps  = 0
local function updateDelay() return 1 / stepsPerSec end
local function sliderT()
    return math.log(stepsPerSec / SPEED_MIN) / math.log(SPEED_MAX / SPEED_MIN)
end
local function setSpeedFromT(t)
    t = math.max(0, math.min(1, t))
    stepsPerSec = SPEED_MIN * (SPEED_MAX / SPEED_MIN) ^ t
    updateTimer = 0
end

-- ---- частота развёртки: измеряется, а не назначается ----
local function displayHz()
    local _, _, flags = love.window.getMode()
    local hz = flags.refreshrate or 0
    if hz > 0 then return hz end
    local avg = love.timer.getAverageDelta()
    if avg > 0 then return 1 / avg end
    return 0
end

-- ---- измерители: окно ровно в одну секунду = hz кадров ----
local function newMeter(n)
    return {n = math.max(1, math.ceil(n)), buf = {}, i = 0, sum = 0, count = 0, last = 0}
end
local function meterPush(m, v)
    m.i = m.i % m.n + 1
    m.sum = m.sum - (m.buf[m.i] or 0) + v
    m.buf[m.i] = v
    if m.count < m.n then m.count = m.count + 1 end
    m.last = v
end
local function meterAvg(m) return m.count > 0 and m.sum / m.count or 0 end
local function meterPeak(m) return math.max(m.last, meterAvg(m)) end
local function meterRate(m) return m.count > 0 and m.sum * m.n / m.count or 0 end

local blockCost, otherCost, stepsDone

-- ---- UI ----
local HELP = {
    "SPACE   — Пауза / Старт",
    "R       — Случайно вокруг вида",
    "C       — Очистить поле",
    "ЛКМ / ПКМ — Рисовать / Стирать",
    "Колесо  — Зум (над панелью — скорость)",
    "СКМ     — Панорама",
    "WASD / стрелки — Панорама",
    "[ / ]   — Скорость /1.25 / ×1.25",
}
local STAT_LINES = 3
local PAD, LINE_GAP = 12, 4
local slider  = {x = 0, y = 0, w = 0, h = 14, dragging = false}
local uiPanel = {x = 0, y = 0, w = 0, h = 0}

-- ---- uniform cache ----
local lastUniforms = {}
local function sendUniform(name, tex)
    if lastUniforms[name] ~= tex then
        logicShader:send(name, tex)
        lastUniforms[name] = tex
    end
end
local function resetUniformCache()
    for k in pairs(lastUniforms) do lastUniforms[k] = nil end
end

-- порядок совпадает с uniform'ами шейдера
local NEIGHBORS = {
    {"texL",  -1,  0},
    {"texR",   1,  0},
    {"texU",   0, -1},
    {"texD",   0,  1},
    {"texUL", -1, -1},
    {"texUR",  1, -1},
    {"texDL", -1,  1},
    {"texDR",  1,  1},
}

-- ---- чанки ----
local function chunkKey(cx, cy) return cx .. ":" .. cy end

local function newR8(w, h)
    local cv = love.graphics.newCanvas(w, h, {format = "r8"})
    cv:setFilter("nearest", "nearest")
    cv:setWrap("clamp", "clamp")
    cv:renderTo(function() love.graphics.clear(0, 0, 0, 1) end)
    return cv
end

local function getOrCreateChunk(cx, cy)
    local k = chunkKey(cx, cy)
    local c = chunks[k]
    if c then return c end
    c = {
        cx = cx, cy = cy,
        front  = newR8(CHUNK_SIZE, CHUNK_SIZE),
        back   = newR8(CHUNK_SIZE, CHUNK_SIZE),
        small  = newR8(REDUCE, REDUCE),
        nb     = {},
        live   = false,
        active = false,
    }
    chunks[k] = c
    return c
end

-- ---- камера ----
local function cellPx() return BASE_CELL_PX * cam.zoom end
local function screenToWorld(sx, sy)
    local w, h = love.graphics.getDimensions()
    local cp = cellPx()
    return cam.x + (sx - w/2) / cp, cam.y + (sy - h/2) / cp
end
local function worldToScreen(wx, wy)
    local w, h = love.graphics.getDimensions()
    local cp = cellPx()
    return (wx - cam.x) * cp + w/2, (wy - cam.y) * cp + h/2
end
local function zoomAt(sx, sy, factor)
    local wx, wy = screenToWorld(sx, sy)
    cam.zoom = math.max(MIN_ZOOM, math.min(MAX_ZOOM, cam.zoom * factor))
    local cp = cellPx()
    local w, h = love.graphics.getDimensions()
    cam.x = wx - (sx - w/2) / cp
    cam.y = wy - (sy - h/2) / cp
end

-- ---- активное множество = живые чанки, дилатированные на R колец ----
-- здесь же кэшируются ссылки на соседей: в горячем цикле шага не должно
-- оставаться ни конкатенации ключей, ни поиска по хеш-таблице
local function rebuildActive(R)
    haloChunks = R
    local live = {}
    for _, c in pairs(chunks) do
        c.active = false
        if c.live then live[#live + 1] = c end
    end
    for _, c in ipairs(live) do
        for dy = -R, R do
            for dx = -R, R do
                getOrCreateChunk(c.cx + dx, c.cy + dy).active = true
            end
        end
    end
    local removed = false
    for k, c in pairs(chunks) do
        if not c.active then
            chunks[k] = nil
            removed = true
        end
    end
    if removed then resetUniformCache() end

    activeList = {}
    for _, c in pairs(chunks) do
        if c.active then
            activeList[#activeList + 1] = c
            local nb = c.nb
            for i = 1, #NEIGHBORS do
                local d = NEIGHBORS[i]
                nb[i] = chunks[chunkKey(c.cx + d[2], c.cy + d[3])]
            end
        end
    end
end

-- ---- клетки ----
local function setCell(wx, wy, state)
    local cx = math.floor(wx / CHUNK_SIZE)
    local cy = math.floor(wy / CHUNK_SIZE)
    local lx = wx - cx * CHUNK_SIZE
    local ly = wy - cy * CHUNK_SIZE
    local c = getOrCreateChunk(cx, cy)
    local v = state and 1 or 0
    c.front:renderTo(function()
        love.graphics.setShader()
        love.graphics.setColor(v, 0, 0, 1)
        love.graphics.rectangle("fill", lx, ly, 1, 1)
    end)
    c.live = true
    fieldDirty = true
end

local function clearCells()
    chunks = {}
    activeList = {}
    resetUniformCache()
    fieldDirty, liveChanged = false, false
    stepsSincePresence = 0
end

local function randomizeAround(wx, wy, radius)
    local x1, y1 = wx - radius, wy - radius
    local x2, y2 = wx + radius, wy + radius
    local c1x, c1y = math.floor(x1 / CHUNK_SIZE), math.floor(y1 / CHUNK_SIZE)
    local c2x, c2y = math.floor(x2 / CHUNK_SIZE), math.floor(y2 / CHUNK_SIZE)
    for cy = c1y, c2y do
        for cx = c1x, c2x do
            local c = getOrCreateChunk(cx, cy)
            local ix1 = math.max(x1, cx * CHUNK_SIZE) - cx * CHUNK_SIZE
            local iy1 = math.max(y1, cy * CHUNK_SIZE) - cy * CHUNK_SIZE
            local ix2 = math.min(x2, (cx + 1) * CHUNK_SIZE - 1) - cx * CHUNK_SIZE
            local iy2 = math.min(y2, (cy + 1) * CHUNK_SIZE - 1) - cy * CHUNK_SIZE
            local iw, ih = ix2 - ix1 + 1, iy2 - iy1 + 1
            if iw > 0 and ih > 0 then
                local parts = {}
                for i = 1, iw * ih do
                    -- именно 255: шейдер сравнивает нормализованное значение с 0.5
                    parts[i] = (love.math.random() < 0.3) and "\255" or "\0"
                end
                local imgData = love.image.newImageData(iw, ih, "r8", table.concat(parts))
                local img = love.graphics.newImage(imgData)
                c.front:renderTo(function()
                    love.graphics.setShader()
                    love.graphics.setColor(1, 1, 1, 1)
                    love.graphics.draw(img, ix1, iy1)
                end)
                img:release()
                imgData:release()
            end
            c.live = true
        end
    end
    fieldDirty = true
end

-- ---- шаг симуляции ----
local function stepAll()
    love.graphics.setShader(logicShader)
    love.graphics.setColor(1, 1, 1, 1)
    local n = #activeList
    for i = 1, n do
        local c = activeList[i]
        local nb = c.nb
        for k = 1, #NEIGHBORS do
            local nc = nb[k]
            sendUniform(NEIGHBORS[k][1], nc and nc.front or emptyTex)
        end
        love.graphics.setCanvas(c.back)
        love.graphics.draw(c.front)
    end
    love.graphics.setShader()
    love.graphics.setCanvas()
    for i = 1, n do
        local c = activeList[i]
        c.front, c.back = c.back, c.front
    end
end

-- ---- карта живых чанков: GPU-редукция + один readback ----
local function ensureAtlas(n)
    if presenceAtlas and n <= atlasW * atlasW then return end
    while atlasW * atlasW < n do atlasW = atlasW * 2 end
    if presenceAtlas then presenceAtlas:release() end
    presenceAtlas = newR8(atlasW, atlasW)
end

local function updatePresence()
    local list = activeList
    local n = #list
    if n == 0 then return false end
    ensureAtlas(n)

    love.graphics.setColor(1, 1, 1, 1)

    love.graphics.setShader(reduceShader)
    local s = REDUCE / CHUNK_SIZE
    for i = 1, n do
        local c = list[i]
        love.graphics.setCanvas(c.small)
        love.graphics.draw(c.front, 0, 0, 0, s, s)
    end

    love.graphics.setCanvas(presenceAtlas)
    love.graphics.clear(0, 0, 0, 1)
    love.graphics.setShader(collapseShader)
    local inv = 1 / REDUCE
    for i = 1, n do
        local slot = i - 1
        love.graphics.draw(list[i].small, slot % atlasW, math.floor(slot / atlasW), 0, inv, inv)
    end
    love.graphics.setShader()
    love.graphics.setCanvas()

    -- readback синхронизирует конвейер: замер блока = реальная цена шагов
    local data = presenceAtlas:newImageData()
    local changed = false
    for i = 1, n do
        local c = list[i]
        local slot = i - 1
        local r = data:getPixel(slot % atlasW, math.floor(slot / atlasW))
        local nowLive = r > 0
        if nowLive ~= c.live then
            c.live = nowLive
            changed = true
        end
    end
    data:release()
    return changed
end

-- ---- шрифт ----
local function loadFont(size)
    local paths = {
        "C:/Windows/Fonts/segoeui.ttf",
        "C:/Windows/Fonts/arial.ttf",
        "C:/Windows/Fonts/calibri.ttf",
        "/System/Library/Fonts/Supplemental/Arial.ttf",
        "/Library/Fonts/Arial.ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        "/usr/share/fonts/TTF/DejaVuSans.ttf",
    }
    for _, p in ipairs(paths) do
        local f = io.open(p, "rb")
        if f then
            local data = f:read("*a")
            f:close()
            local ok, font = pcall(function()
                local fd = love.filesystem.newFileData(data, "font.ttf")
                local fnt = love.graphics.newFont(fd, size, "normal")
                fnt:setFilter("linear", "linear")
                return fnt
            end)
            if ok and font then return font end
        end
    end
    if love.filesystem.getInfo("arial.ttf") then
        local fnt = love.graphics.newFont("arial.ttf", size, "normal")
        fnt:setFilter("linear", "linear")
        return fnt
    end
    local fnt = love.graphics.newFont(size, "normal")
    fnt:setFilter("linear", "linear")
    return fnt
end

local function pointInRect(px, py, r)
    return px >= r.x and px <= r.x + r.w and py >= r.y and py <= r.y + r.h
end
local function updateSliderFromMouse(mx)
    setSpeedFromT((mx - slider.x) / slider.w)
end

-- ---- love callbacks ----
local GPU_DEFS = string.format([[
#define CHUNK %d.0
#define REDUCE %d
#define REDUCE_F %d.0
]], CHUNK_SIZE, REDUCE, REDUCE)

local updateNonSim, blockTime = 0, 0

function love.load()
    gameFont = loadFont(fontSize)
    love.graphics.setFont(gameFont)
    love.graphics.setDefaultFilter("linear", "linear")

    local hz = displayHz()
    local window = hz > 0 and hz or 1
    blockCost = newMeter(window)
    otherCost = newMeter(window)
    stepsDone = newMeter(window)
    stepBudget = math.max(1, math.ceil(stepsPerSec / window))

    emptyTex = newR8(1, 1)
    presenceAtlas = newR8(atlasW, atlasW)

    logicShader = love.graphics.newShader([[
        uniform Image texL;
        uniform Image texR;
        uniform Image texU;
        uniform Image texD;
        uniform Image texUL;
        uniform Image texUR;
        uniform Image texDL;
        uniform Image texDR;
        uniform float chunkSize;
        vec4 effect(vec4 color, Image tex, vec2 tc, vec2 sc) {
            float cs = chunkSize;
            float cellX = floor(tc.x * cs);
            float cellY = floor(tc.y * cs);
            float self = Texel(tex, tc).r;
            int n = 0;
            for (int dy = -1; dy <= 1; dy++) {
                for (int dx = -1; dx <= 1; dx++) {
                    if (dx == 0 && dy == 0) continue;
                    float nx = cellX + float(dx);
                    float ny = cellY + float(dy);
                    float v = 0.0;
                    if (nx >= 0.0 && nx < cs && ny >= 0.0 && ny < cs) {
                        v = Texel(tex, vec2((nx + 0.5) / cs, (ny + 0.5) / cs)).r;
                    } else if (nx < 0.0 && ny >= 0.0 && ny < cs) {
                        v = Texel(texL, vec2((nx + cs + 0.5) / cs, (ny + 0.5) / cs)).r;
                    } else if (nx >= cs && ny >= 0.0 && ny < cs) {
                        v = Texel(texR, vec2((nx - cs + 0.5) / cs, (ny + 0.5) / cs)).r;
                    } else if (ny < 0.0 && nx >= 0.0 && nx < cs) {
                        v = Texel(texU, vec2((nx + 0.5) / cs, (ny + cs + 0.5) / cs)).r;
                    } else if (ny >= cs && nx >= 0.0 && nx < cs) {
                        v = Texel(texD, vec2((nx + 0.5) / cs, (ny - cs + 0.5) / cs)).r;
                    } else if (nx < 0.0 && ny < 0.0) {
                        v = Texel(texUL, vec2((nx + cs + 0.5) / cs, (ny + cs + 0.5) / cs)).r;
                    } else if (nx >= cs && ny < 0.0) {
                        v = Texel(texUR, vec2((nx - cs + 0.5) / cs, (ny + cs + 0.5) / cs)).r;
                    } else if (nx < 0.0 && ny >= cs) {
                        v = Texel(texDL, vec2((nx + cs + 0.5) / cs, (ny - cs + 0.5) / cs)).r;
                    } else if (nx >= cs && ny >= cs) {
                        v = Texel(texDR, vec2((nx - cs + 0.5) / cs, (ny - cs + 0.5) / cs)).r;
                    }
                    if (v > 0.5) n++;
                }
            }
            float alive = 0.0;
            if (self > 0.5) {
                if (n == 2 || n == 3) alive = 1.0;
            } else if (n == 3) {
                alive = 1.0;
            }
            return vec4(alive, 0.0, 0.0, 1.0);
        }
    ]])
    logicShader:send("chunkSize", CHUNK_SIZE)
    for i = 1, #NEIGHBORS do
        local name = NEIGHBORS[i][1]
        logicShader:send(name, emptyTex)
        lastUniforms[name] = emptyTex
    end

    renderShader = love.graphics.newShader([[
        vec4 effect(vec4 color, Image tex, vec2 tc, vec2 sc) {
            float v = Texel(tex, tc).r;
            if (v > 0.5) return vec4(0.35, 0.95, 0.42, 1.0);
            return vec4(0.0, 0.0, 0.0, 0.0);
        }
    ]])

    reduceShader = love.graphics.newShader(GPU_DEFS .. [[
        vec4 effect(vec4 color, Image tex, vec2 tc, vec2 sc) {
            float block = CHUNK / REDUCE_F;
            float bx = floor(tc.x * REDUCE_F) * block;
            float by = floor(tc.y * REDUCE_F) * block;
            float m = 0.0;
            for (int y = 0; y < REDUCE; y++) {
                for (int x = 0; x < REDUCE; x++) {
                    vec2 p = (vec2(bx, by) + vec2(float(x), float(y)) + 0.5) / CHUNK;
                    m = max(m, Texel(tex, p).r);
                }
            }
            return vec4(m, 0.0, 0.0, 1.0);
        }
    ]])

    collapseShader = love.graphics.newShader(GPU_DEFS .. [[
        vec4 effect(vec4 color, Image tex, vec2 tc, vec2 sc) {
            float m = 0.0;
            for (int y = 0; y < REDUCE; y++) {
                for (int x = 0; x < REDUCE; x++) {
                    m = max(m, Texel(tex, (vec2(float(x), float(y)) + 0.5) / REDUCE_F).r);
                }
            }
            return vec4(m, 0.0, 0.0, 1.0);
        }
    ]])

    local lineH = gameFont:getHeight() + LINE_GAP
    local labelW = gameFont:getWidth("Скорость:")
    local valueW = gameFont:getWidth(string.format("%d/s", SPEED_MAX))
    local textW = 0
    for _, s in ipairs(HELP) do textW = math.max(textW, gameFont:getWidth(s)) end
    slider.w = textW - labelW - valueW - PAD * 2
    slider.x = PAD + labelW + PAD
    uiPanel.w = math.ceil(textW + PAD * 2)
    uiPanel.h = math.ceil(PAD * 2 + (#HELP + STAT_LINES) * lineH + slider.h)
    slider.y  = uiPanel.h - PAD - slider.h

    randomizeAround(0, 0, CHUNK_SIZE / 4)
    rebuildActive(haloForSteps(stepBudget))
end

function love.update(dt)
    local tStart = love.timer.getTime()
    local hz = displayHz()
    local frameBudget = (hz > 0) and (1 / hz) or 0

    local cp = cellPx()
    local speed = PAN_SPEED / cp * dt
    if love.keyboard.isDown("a", "left")  then cam.x = cam.x - speed end
    if love.keyboard.isDown("d", "right") then cam.x = cam.x + speed end
    if love.keyboard.isDown("w", "up")    then cam.y = cam.y - speed end
    if love.keyboard.isDown("s", "down")  then cam.y = cam.y + speed end

    local mx, my = love.mouse.getPosition()
    if not pointInRect(mx, my, uiPanel) then
        local wx, wy = screenToWorld(mx, my)
        local cx, cy = math.floor(wx), math.floor(wy)
        if love.mouse.isDown(1) then
            setCell(cx, cy, true)
        elseif love.mouse.isDown(2) then
            setCell(cx, cy, false)
        end
    end
    if slider.dragging then updateSliderFromMouse(mx) end

    local planned = (hz > 0) and math.ceil(stepsPerSec / hz) or 0

    -- регулятор бюджета: только измеренное время, никакой модели «цены шага»
    local other    = meterPeak(otherCost)          -- ввод + перестройка + отрисовка
    local simRoom  = frameBudget - other           -- что осталось симуляции
    local block    = meterPeak(blockCost)          -- прошлый блок шагов
    local overloaded = block > simRoom
    if lastSteps > 0 then
        if overloaded then
            local ratio = (block > 0) and math.max(0, simRoom) / block or 0
            stepBudget = math.max(1, math.floor(stepBudget * ratio))
        else
            local free = (simRoom > 0) and (simRoom - block) / simRoom or 0
            stepBudget = stepBudget + math.max(1, math.floor(stepBudget * free))
        end
    end
    stepBudget = math.min(stepBudget, math.max(planned, 1))

    local S = 0
    if not isPaused and hz > 0 then
        local delay = updateDelay()
        local debtCap = math.max(frameBudget, delay)
        updateTimer = math.min(updateTimer + dt, debtCap)
        local wanted = math.floor(updateTimer / delay)
        if wanted > 0 then
            S = math.min(wanted, stepBudget)
            updateTimer = updateTimer - S * delay
        end
    end
    frameSteps = S

    local R = haloForSteps(math.max(S, planned))
    local budget = haloBudget(R)

    local t0 = love.timer.getTime()

    -- инвариант S*r <= R*C: не влезаем в бюджет гало — карта обновляется ДО шагов
    if stepsSincePresence + S > budget then
        liveChanged = updatePresence() or liveChanged
        stepsSincePresence = 0
    end

    if liveChanged or fieldDirty or R ~= haloChunks then
        rebuildActive(R)
        liveChanged, fieldDirty = false, false
    end

    if S > 0 then
        for _ = 1, S do stepAll() end
        stepsSincePresence = stepsSincePresence + S
        -- readback дорог: пропускаем, пока бюджет гало не выбран и кадр перегружен
        if not overloaded or stepsSincePresence >= budget then
            liveChanged = updatePresence() or liveChanged
            stepsSincePresence = 0
        end
    end

    blockTime = love.timer.getTime() - t0
    if S > 0 then meterPush(blockCost, blockTime) end
    meterPush(stepsDone, S)
    actualSpeed = meterRate(stepsDone)
    lastSteps = S

    updateNonSim = love.timer.getTime() - tStart - blockTime
end

function love.draw()
    local tStart = love.timer.getTime()
    local w, h = love.graphics.getDimensions()
    local cp = cellPx()
    love.graphics.clear(0.08, 0.08, 0.10, 1)

    local left,  top    = screenToWorld(0, 0)
    local right, bottom = screenToWorld(w, h)

    if cp >= 4 then
        love.graphics.setColor(0.18, 0.18, 0.22, 1)
        love.graphics.setLineWidth(1)
        for gx = math.floor(left), math.ceil(right) do
            local sx = worldToScreen(gx, 0)
            love.graphics.line(sx, 0, sx, h)
        end
        for gy = math.floor(top), math.ceil(bottom) do
            local _, sy = worldToScreen(0, gy)
            love.graphics.line(0, sy, w, sy)
        end
    end

    local cLeft   = math.floor(left / CHUNK_SIZE)
    local cRight  = math.floor(right / CHUNK_SIZE)
    local cTop    = math.floor(top / CHUNK_SIZE)
    local cBottom = math.floor(bottom / CHUNK_SIZE)

    love.graphics.setShader(renderShader)
    love.graphics.setColor(1, 1, 1, 1)
    for cy = cTop, cBottom do
        for cx = cLeft, cRight do
            local c = chunks[chunkKey(cx, cy)]
            if c and c.active then
                local sx, sy = worldToScreen(cx * CHUNK_SIZE, cy * CHUNK_SIZE)
                love.graphics.draw(c.front, sx, sy, 0, cp, cp)
            end
        end
    end
    love.graphics.setShader()

    love.graphics.setColor(0, 0, 0, 0.55)
    love.graphics.rectangle("fill", 0, 0, uiPanel.w, uiPanel.h)

    local lineH = gameFont:getHeight() + LINE_GAP
    local y = PAD
    love.graphics.setColor(1, 1, 1, 1)
    for _, s in ipairs(HELP) do
        love.graphics.print(s, PAD, y)
        y = y + lineH
    end

    local liveCount = 0
    for _, c in pairs(chunks) do
        if c.live then liveCount = liveCount + 1 end
    end

    love.graphics.setColor(0.8, 0.8, 0.85, 1)
    love.graphics.print(string.format("FPS %d   Zoom %.2fx   Чанки %d / %d",
        love.timer.getFPS(), cam.zoom, liveCount, #activeList), PAD, y)
    y = y + lineH

    local budget = haloBudget(haloChunks)
    if stepsSincePresence >= budget then
        love.graphics.setColor(1, 0.75, 0.3, 1)
    else
        love.graphics.setColor(0.8, 0.8, 0.85, 1)
    end
    love.graphics.print(string.format("Гало %d×%d = %d кл   без карты %d / %d   %d ш/кадр",
        haloChunks, CHUNK_SIZE, haloChunks * CHUNK_SIZE,
        stepsSincePresence, budget, frameSteps), PAD, y)
    y = y + lineH

    love.graphics.setColor(0.8, 0.8, 0.85, 1)
    love.graphics.print(string.format("Скорость: цель %d/s   факт %d/s",
        math.floor(stepsPerSec + 0.5), math.floor(actualSpeed + 0.5)), PAD, y)

    love.graphics.setColor(1, 1, 1, 1)
    love.graphics.print("Скорость:", PAD, slider.y - 2)
    love.graphics.setColor(0.25, 0.25, 0.30, 1)
    love.graphics.rectangle("fill", slider.x, slider.y, slider.w, slider.h, 3, 3)
    local fillW = math.floor(slider.w * sliderT())
    love.graphics.setColor(0.35, 0.95, 0.42, 1)
    love.graphics.rectangle("fill", slider.x, slider.y, fillW, slider.h, 3, 3)
    love.graphics.setColor(1, 1, 1, 1)
    love.graphics.circle("fill", slider.x + fillW, slider.y + slider.h/2, slider.h/2 + 2)
    love.graphics.setColor(0.8, 0.8, 0.85, 1)
    local txt = (stepsPerSec < 10) and string.format("%.1f/s", stepsPerSec)
                                   or string.format("%d/s", math.floor(stepsPerSec + 0.5))
    love.graphics.print(txt, slider.x + slider.w + PAD, slider.y - 2)

    if isPaused then
        love.graphics.setColor(1, 0.35, 0.35, 1)
        love.graphics.print("PAUSED", PAD, h - gameFont:getHeight() - PAD)
    end

    meterPush(otherCost, updateNonSim + (love.timer.getTime() - tStart))
end

function love.wheelmoved(_, dy)
    if dy == 0 then return end
    local mx, my = love.mouse.getPosition()
    if pointInRect(mx, my, uiPanel) then
        stepsPerSec = math.max(SPEED_MIN, math.min(SPEED_MAX,
            stepsPerSec * (dy > 0 and WHEEL_FACTOR or 1 / WHEEL_FACTOR)))
        updateTimer = 0
    else
        zoomAt(mx, my, dy > 0 and WHEEL_FACTOR or 1 / WHEEL_FACTOR)
    end
end

function love.mousepressed(mx, my, button)
    if button == 3 then panning = true
    elseif button == 1 and pointInRect(mx, my, slider) then
        slider.dragging = true
        updateSliderFromMouse(mx)
    end
end

function love.mousereleased(_, _, button)
    if button == 3 then panning = false end
    if button == 1 then slider.dragging = false end
end

function love.mousemoved(mx, _, dx, dy)
    if panning then
        local cp = cellPx()
        cam.x = cam.x - dx / cp
        cam.y = cam.y - dy / cp
    end
    if slider.dragging then updateSliderFromMouse(mx) end
end

function love.keypressed(k)
    if k == "space" then
        isPaused = not isPaused
        updateTimer = 0
    elseif k == "r" then
        local w, h = love.graphics.getDimensions()
        local wx1, wy1 = screenToWorld(0, 0)
        local wx2, wy2 = screenToWorld(w, h)
        local cx = math.floor((wx1 + wx2) / 2)
        local cy = math.floor((wy1 + wy2) / 2)
        local r = math.min(math.max(
            math.ceil((wx2 - wx1) / 2),
            math.ceil((wy2 - wy1) / 2)), CHUNK_SIZE)
        randomizeAround(cx, cy, r)
    elseif k == "c" then
        clearCells()
    elseif k == "[" then
        stepsPerSec = math.max(SPEED_MIN, stepsPerSec / SPEED_KEY_FACTOR)
        updateTimer = 0
    elseif k == "]" then
        stepsPerSec = math.min(SPEED_MAX, stepsPerSec * SPEED_KEY_FACTOR)
        updateTimer = 0
    end
end