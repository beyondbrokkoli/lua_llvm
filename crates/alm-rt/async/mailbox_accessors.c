
#include "state_types.c"

EXPORT uint8_t alm_async_key_get(int win_id, int key) {
    if (win_id < 0 || win_id >= ALM_ASYNC_MAX_WINDOWS) return 0;
    if (key < 0 || key >= 512) return 0;
    return L_R(g_engine.mailbox.tenants[win_id].keys[key]);
}

EXPORT void alm_async_key_set(int win_id, int key, uint8_t val) {
    if (win_id < 0 || win_id >= ALM_ASYNC_MAX_WINDOWS) return;
    if (key < 0 || key >= 512) return;
    S(g_engine.mailbox.tenants[win_id].keys[key], val);
}

EXPORT float alm_async_mouse_dx_get(int win_id) {
    if (win_id < 0 || win_id >= ALM_ASYNC_MAX_WINDOWS) return 0.0f;
    return L_R(g_engine.mailbox.tenants[win_id].mouse_dx);
}

EXPORT void alm_async_mouse_delta_set(int win_id, float dx, float dy) {
    if (win_id < 0 || win_id >= ALM_ASYNC_MAX_WINDOWS) return;
    S(g_engine.mailbox.tenants[win_id].mouse_dx, dx);
    S(g_engine.mailbox.tenants[win_id].mouse_dy, dy);
}

EXPORT int alm_async_running_get(void) {
    return L(g_engine.mailbox.is_running);
}

EXPORT void alm_async_running_set(int running) {
    S(g_engine.mailbox.is_running, running);
}
