-- ============================================================
--  Принудительно включаем DPI awareness ДО создания окна.
--  Это ключ к чёткому шрифту на HiDPI-экранах Windows.
-- ============================================================
function love.conf(t)
    -- Попытка включить per-monitor v2 awareness (Windows 10 1703+)
    -- через FFI. На Linux/macOS просто молча не сработает.
    local ok, ffi = pcall(require, "ffi")
    if ok then
        pcall(ffi.cdef, [[
            int SetProcessDPIAware(void);
            int SetProcessDpiAwarenessContext(void* value);
        ]])
        -- DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2 = -4
        pcall(function()
            ffi.C.SetProcessDpiAwarenessContext(ffi.cast("void*", -4))
        end)
        -- Фолбэк для старых Windows (Vista+)
        pcall(function() ffi.C.SetProcessDPIAware() end)
    end

    t.identity = "glyphlab"
    t.version  = "11.4"
    t.console  = false

    t.window.title      = "GLYPH LAB — бесконечная карта жизни"
    t.window.width      = 1024
    t.window.height     = 700
    t.window.minwidth   = 660
    t.window.minheight  = 520
    t.window.resizable  = true
    t.window.fullscreen = false
    t.window.borderless = false
    t.window.highdpi    = true
    t.window.msaa       = 0
    t.window.vsync      = 1

    t.highdpi           = true      -- LÖVE 12

    t.modules.physics   = false
    t.modules.joystick  = false
end