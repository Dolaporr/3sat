"""Audit BlackPebble(G, c) <= BatchGame(G, c) + 1, R-round batch game values,
and Model-W write-once RAM DAG execution legality with path lifting.
"""
from functools import lru_cache
import random


def black_pebble_number(parents, target):
    """Exact minimum simultaneous black pebbles needed to pebble `target` on a small DAG."""
    n = len(parents)
    par_mask = [0] * n
    for v, ps in enumerate(parents):
        m = 0
        for u in ps:
            m |= 1 << u
        par_mask[v] = m

    # BFS on states reachable with <= k pebbles (incremental in k)
    for cap in range(1, n + 1):
        seen = {0}
        stack = [0]
        found = False
        while stack:
            mask = stack.pop()
            if (mask >> target) & 1:
                found = True
                break
            pop = mask.bit_count()
            # Remove any pebble
            m = mask
            while m:
                lsb = m & -m
                nxt = mask ^ lsb
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
                m ^= lsb
            # Place a pebble if parents are all present and pop < cap
            if pop < cap:
                for v in range(n):
                    if not ((mask >> v) & 1) and (mask & par_mask[v]) == par_mask[v]:
                        nxt = mask | (1 << v)
                        if nxt not in seen:
                            seen.add(nxt)
                            stack.append(nxt)
        if found:
            return cap
    return n


def batch_game_value(parents, target, max_rounds=None):
    """Exact minimum total pebble placements in the R-round batch 2-person pebble game
    (named-writer game) on a topologically ordered DAG (parents[v] < v)."""
    n = len(parents)
    par_mask = [0] * n
    for v, ps in enumerate(parents):
        m = 0
        for u in ps:
            m |= 1 << u
        par_mask[v] = m

    if max_rounds is None:
        max_rounds = n

    @lru_cache(maxsize=None)
    def solve(pebbled, c, rounds_left):
        # Only pebbles strictly below c matter
        pebbled &= (1 << c) - 1
        if (pebbled & par_mask[c]) == par_mask[c]:
            return 0
        if rounds_left == 0:
            return 10**9
        # Candidate vertices strictly below c not yet pebbled
        avail = [v for v in range(c) if not ((pebbled >> v) & 1)]
        if rounds_left == 1:
            # Last round: Pebbler must place ALL ancestors of c in G \ pebbled
            anc = 0
            stack = [u for u in parents[c] if not ((pebbled >> u) & 1)]
            while stack:
                u = stack.pop()
                if not ((anc >> u) & 1):
                    anc |= 1 << u
                    for w in parents[u]:
                        if not ((pebbled >> w) & 1):
                            stack.append(w)
            return anc.bit_count()

        best = 10**9
        m_av = len(avail)
        # Enumerate nonempty subsets Q of avail
        for sub in range(1, 1 << m_av):
            q_size = sub.bit_count()
            if q_size >= best:
                continue
            q_mask = 0
            q_verts = []
            for bit in range(m_av):
                if (sub >> bit) & 1:
                    v = avail[bit]
                    q_mask |= 1 << v
                    q_verts.append(v)
            new_p = pebbled | q_mask
            worst = solve(new_p, c, rounds_left - 1)
            if q_size + worst >= best:
                continue
            for v in q_verts:
                w = solve(new_p, v, rounds_left - 1)
                if w > worst:
                    worst = w
                if q_size + worst >= best:
                    break
            if q_size + worst < best:
                best = q_size + worst
        return best

    return solve(0, target, max_rounds)


def make_chain(n):
    return [[] if i == 0 else [i - 1] for i in range(n)]


def make_pyramid(k):
    """Height-k pyramid: k*(k+1)/2 vertices, in-degree <= 2."""
    # Row r (0..k-1) has k-r vertices; row 0 are sources, row k-1 is sink.
    idx = {}
    cur = 0
    for r in range(k):
        for c in range(k - r):
            idx[(r, c)] = cur
            cur += 1
    parents = [[] for _ in range(cur)]
    for r in range(1, k):
        for c in range(k - r):
            parents[idx[(r, c)]] = [idx[(r - 1, c)], idx[(r - 1, c + 1)]]
    return parents


def make_binary_tree(height):
    """Complete binary tree of `height` levels (2^height - 1 vertices, root at end)."""
    n = (1 << height) - 1
    # Reverse BFS numbering so children < parent
    parents = [[] for _ in range(n)]
    # Standard heap indices 1..n reversed via v -> n - idx
    for h_idx in range(1, n + 1):
        v = n - h_idx
        lc = 2 * h_idx
        rc = 2 * h_idx + 1
        ps = []
        if lc <= n:
            ps.append(n - lc)
        if rc <= n:
            ps.append(n - rc)
        parents[v] = sorted(ps)
    return parents


def run_model_w_dag_evaluator(parents):
    """Simulate the 3-step-per-vertex Model-W write-once RAM on an in-degree-2 TopDAG.
    Verify: every cell is written at most once, never loaded before written, and every
    directed edge u -> v lifts to a step-DAG edge writeStep(u) -> loadStep(v) -> writeStep(v).
    """
    written_at = {}
    step_edges = []
    step = 0
    for v, ps in enumerate(parents):
        assert len(ps) <= 2
        for slot in range(2):
            if slot < len(ps):
                u = ps[slot]
                assert u < v
                assert u in written_at, f"W-VIOLATION: unwritten load of {u} at step {step}"
                step_edges.append((written_at[u], step))
            if step > 0:
                step_edges.append((step - 1, step))
            step += 1
        # Store vertex v at cell v
        assert v not in written_at, f"W-VIOLATION: second write to {v} at step {step}"
        written_at[v] = step
        assert step == 3 * v + 2
        if step > 0:
            step_edges.append((step - 1, step))
        step += 1
    # Verify exact path lifting on every edge u -> v
    adj = {}
    for a, b in step_edges:
        adj.setdefault(a, set()).add(b)
    for v, ps in enumerate(parents):
        for slot, u in enumerate(ps):
            assert (3 * v + slot) in adj[3 * u + 2]
            if slot == 0:
                assert (3 * v + 1) in adj[3 * v]
                assert (3 * v + 2) in adj[3 * v + 1]
            else:
                assert (3 * v + 2) in adj[3 * v + 1]
    return step, len(step_edges)


if __name__ == "__main__":
    # 1. Structured DAGs: exact BlackPebble vs BatchGame(R=1,2,3,inf)
    families = [
        ("chain-8", make_chain(8)),
        ("tree-3", make_binary_tree(3)),
        ("pyramid-3", make_pyramid(3)),
        ("pyramid-4", make_pyramid(4)),
    ]
    rows = []
    for name, dag in families:
        t = len(dag) - 1
        bp = black_pebble_number(dag, t)
        bg1 = batch_game_value(dag, t, 1)
        bg2 = batch_game_value(dag, t, 2)
        bg3 = batch_game_value(dag, t, 3)
        bginf = batch_game_value(dag, t, None)
        assert bp <= bginf + 1
        assert bg1 >= bg2 >= bg3 >= bginf
        steps, _ = run_model_w_dag_evaluator(dag)
        assert steps == 3 * len(dag)
        rows.append((name, bp, bg1, bg2, bg3, bginf))

    # 2. Random in-degree-2 DAGs (n = 8, 9): check BlackPebble <= BatchGame + 1
    rng = random.Random(20261129)
    checked_random = 0
    for n in (8, 9):
        for _ in range(25):
            dag = [[]]
            for v in range(1, n):
                k = rng.randint(1, min(2, v))
                dag.append(sorted(rng.sample(range(v), k)))
            bp = black_pebble_number(dag, n - 1)
            bg = batch_game_value(dag, n - 1, None)
            assert bp <= bg + 1, f"violation: bp={bp}, bg={bg}"
            run_model_w_dag_evaluator(dag)
            checked_random += 1

    # 3. Larger 128-node layered expander DAG in Model-W evaluator
    layered = [[] for _ in range(16)]
    for layer in range(1, 8):
        base = (layer - 1) * 16
        for j in range(16):
            p1 = base + ((j * 5 + layer) % 16)
            p2 = base + ((j * 11 + 3 * layer + 1) % 16)
            if p1 == p2:
                p2 = base + ((p2 + 1) % 16)
            layered.append(sorted([p1, p2]))
    big_steps, big_edges = run_model_w_dag_evaluator(layered)
    assert big_steps == 3 * len(layered)

    print("structured (name, BlackPebble, R=1, R=2, R=3, R=inf):", rows)
    print("random in-degree-2 DAGs checked (bp <= bg + 1, Model-W OK):", checked_random)
    print("128-node layered Model-W steps and lifted edges:", big_steps, big_edges)
