-- Easier problems first for newcomers (app/api/desk/next, lib/newcomer.ts): whether a handle has an accepted solution, and its
-- latest finished leases. Read-only: one function and its branch of oma_api. No table, no row, no index and no grant of
-- anything that exists is changed. Idempotent. Apply it alone, not while another migration edits oma_api (each one
-- rewrites oma_api from its text of the moment). Not applied: the desk's read is refused and it draws as before (the
-- Worker waits 5 minutes before it asks again); the switch DESK_NEWCOMER is off by default anyway.

begin;

-- accepted: one row at most on index oma_solutions_handle (012, where verdict = 'accepted'). recent: the handle's latest
-- p_n leases that are no longer active, newest first, on index oma_leases_handle_all (handle, created_at desc), 012.
-- The handle as the desk keeps it (as typed).
create or replace function oma_newcomer_state(p_handle text, p_n int) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object(
    'accepted', exists (select 1 from oma_solutions where handle = p_handle and verdict = 'accepted'),
    'recent', coalesce((select json_agg(json_build_object('status', x.status, 'reason', x.reason) order by x.created_at desc) from (
      select status, reason, created_at from oma_leases
      where handle = p_handle and status <> 'active'
      order by created_at desc limit least(greatest(coalesce(p_n, 3), 1), 20)) x), '[]'::json))
$$;
revoke all on function oma_newcomer_state(text, int) from public, anon, authenticated;
grant execute on function oma_newcomer_state(text, int) to service_role;

do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'newcomer_state' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'newcomer_state' then
      return oma_newcomer_state(a->>'handle', coalesce((a->>'n')::int, 3));
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
