-- async_cross_kind_spawn_refuses's resident module (the Card 41
-- two-stage shape; Card 61's ruling execution, option (a) 12-14). The
-- entry consumes arg[1] concretely as Int — the single-typed boundary
-- law fixes the module's boundary to kind 0 — under a nil guard so the
-- --lib boundary probe's empty-args run survives the build (the probe
-- passes no spawn; arg[1] is absent and the consume is skipped; the
-- boundary report still prints, the liberr pin's subject). At resume
-- the boundary's kind is compiled in, so the spawn-table check in
-- async_thread_fn sees kind 0 and refuses any mismatching in_kind
-- before the body ever runs — the consume below is unreachable on the
-- refused spawns.
if arg[1] ~= nil then
    local a = arg[1] + 0
    print(a)
end
return arg
