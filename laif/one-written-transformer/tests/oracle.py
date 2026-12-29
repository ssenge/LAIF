"""CLRS-Text oracle. No files, sampler, or answer data used at inference."""


def decimal(token, places=3):
    """Fixed point by digit placement, including the occasional small exponent."""
    if token == '0':
        return 0
    if token == '1' and places == 3:
        return 1000
    base, _, exponent = token.partition('e')
    whole, _, frac = base.partition('.')
    zeros = places + int(exponent or '0') - len(frac)
    assert zeros >= 0
    return int((whole + frac).ljust(len(whole) + len(frac) + zeros, '0'))


def parse(question):
    name, line, label = question.splitlines()[:3]
    name = name[:-1]
    line = line.split(', initial_trace:')[0]
    args = []
    spellings = None
    if 'A: [[' in line:
        prefix, matrix = line.split('A: [[')
        if prefix:
            args.append(int(prefix[3:-2]))
        rows = matrix[:-2].split('], [')
        if name in ('dag_shortest_paths', 'mst_kruskal'):
            # Three significant figures, even for very small weights.
            places = 3
            for row in rows:
                for word in row.split():
                    base, _, exp = word.partition('e')
                    places = max(places, len(base.partition('.')[2]) - int(exp or '0'))
            args.append([[decimal(t, places) for t in row.split()] for row in rows])
        elif name in ('dijkstra', 'mst_prim', 'bellman_ford', 'floyd_warshall'):
            args.append([[decimal(t) for t in row.split()] for row in rows])
        else:
            args.append([list(map(int, row.split())) for row in rows])
    else:
        for field in line.split(', '):
            key, value = field.split(': ')
            if key == 'target':
                args.append(decimal(value))
                continue
            words = value[1:-1].split()
            if key in ('string', 'd') or line.startswith('string:'):
                args.append(list(map(int, words)))
            else:
                args.append([decimal(t) for t in words])
            if 'pred:' in label:
                spellings = words
    return name, args, spellings


def vector(row):
    return '[' + ' '.join(map(str, row)) + ']'


def render(value, spellings):
    if spellings is not None:
        return '[' + ' '.join(spellings[i] for i in value) + ']'
    if isinstance(value, tuple):
        if isinstance(value[0], list):
            return vector(value[0]) + ', ' + str(value[1])
        return str(value)
    if isinstance(value, list):
        if isinstance(value[0], list):
            return '[' + ', '.join(map(vector, value)) + ']'
        return vector(value)
    return str(value)


def run(parsed, algorithms, observe=None):
    name, args, spellings = parsed
    hints = []

    def emit(state):
        if observe is not None:
            observe(state)
        hints.append(render(state, spellings))

    output = algorithms[name](emit, *args)
    if output is not None:
        if observe is not None:
            observe(output)
        final = render(output, spellings)
    else:
        final = hints[-1]
    if name == 'segments_intersect':
        return final + '\n\n'
    return ', '.join(hints[1:-1]) + ' | ' + final + '\n\n'


def solve(question: str) -> str:
    return run(parse(question), ALGORITHMS)


# One tick is 2**-62, the spacing of binary64 numbers at 0.001.
# This table rounds the exact rational t/1000 just once, before any additions.
def tick_table():
    table = [0]
    shift = 0
    for t in range(1, 1001):
        scaled = t << 62
        if scaled >= 1000 << (53 + shift):
            shift += 1
        divisor = 1000 << shift
        q, r = divmod(scaled, divisor)
        # 1000 = 8 * 125. After cancellation the denominator is odd.
        if r + r > divisor:
            q += 1
        table.append(q << shift)
    return table


TICKS = tick_table()


# Numeric kernels. Helpers keep bulk memory operations explicit.
def fill(n, value=0):
    return [value] * n


def indices(n):
    return list(range(n))


def square(n, value=0):
    rows = []
    for i in range(n):
        rows.append(fill(n, value))
    return rows


def rounded(x):
    """Round a signed integer to 53 significant bits, ties to even."""
    shift = x.bit_length() - 53
    if shift <= 0:
        return x
    q = x >> shift
    half = 1 << (shift - 1)
    remainder = x - (q << shift)
    if remainder > half or (remainder == half and q & 1):
        q += 1
    return q << shift


def signed_ticks(x):
    if x < 0:
        return -TICKS[-x]
    return TICKS[x]


def minimum(emit, a):
    best = 0
    emit(best)
    for i in range(1, len(a)):
        if a[i] < a[best]:
            best = i
        emit(best)


def binary_search(emit, a, target):
    lo, hi = 0, len(a) - 1
    emit((lo, hi))
    while lo < hi:
        mid = (lo + hi) // 2
        if target <= a[mid]:
            hi = mid
        else:
            lo = mid + 1
        emit((lo, hi))


def find_maximum_subarray_kadane(emit, a):
    lo = hi = start = 0
    best = total = signed_ticks(a[0])
    emit((lo, hi))
    for j in range(1, len(a)):
        x = signed_ticks(a[j])
        candidate = rounded(total + x)
        if candidate < x:
            start, total = j, x
        else:
            total = candidate
        if total > best:
            lo, hi, best = start, j, total
        emit((lo, hi))


def insertion_sort(emit, a):
    order = indices(len(a))
    emit(order)
    for j in range(1, len(a)):
        i = j
        while i > 0 and a[order[i - 1]] > a[j]:
            order[i] = order[i - 1]
            i -= 1
        order[i] = j
        emit(order)


def bubble_sort(emit, a):
    order = indices(len(a))
    emit(order)
    for i in range(len(a) - 1):
        for j in range(len(a) - 1, i, -1):
            k = j - 1
            if a[order[j]] < a[order[k]]:
                order[k], order[j] = order[j], order[k]
            emit(order)


def sift(emit, a, order, i, size):
    while True:
        j = i
        left = i + i + 1
        right = left + 1
        if left < size and a[order[left]] > a[order[j]]:
            j = left
        if right < size and a[order[right]] > a[order[j]]:
            j = right
        if j == i:
            emit(order)
            return
        order[i], order[j] = order[j], order[i]
        emit(order)
        i = j


def heapsort(emit, a):
    n = len(a)
    order = indices(n)
    emit(order)
    for i in range(n - 1, -1, -1):
        sift(emit, a, order, i, n)
    for end in range(n - 1, 0, -1):
        order[0], order[end] = order[end], order[0]
        emit(order)
        sift(emit, a, order, 0, end)


def partition(emit, a, order, lo, hi, select):
    pivot = order[hi]
    i = lo
    for j in range(lo, hi):
        if a[order[j]] <= a[pivot]:
            order[i], order[j] = order[j], order[i]
            i += 1
        emit(pivot if select else order)
    order[i], order[hi] = order[hi], order[i]
    emit(pivot if select else order)
    return i


def quicksort(emit, a):
    order = indices(len(a))
    stack = []
    stack.append((0, len(a) - 1))
    while stack:
        lo, hi = stack.pop()
        if lo < hi:
            k = partition(emit, a, order, lo, hi, False)
            stack.append((k + 1, hi))
            stack.append((lo, k - 1))


def quickselect(emit, a):
    order = indices(len(a))
    target = len(a) // 2
    lo, hi = 0, len(a) - 1
    while True:
        k = partition(emit, a, order, lo, hi, True)
        if k == target:
            return
        if k < target:
            lo = k + 1
        else:
            hi = k - 1


def rank_order(values, reverse=False):
    # Reproduce indirect quicksort's permutation of ties before insertion.
    n = len(values)
    order = indices(n)
    if reverse:
        values = values.copy()
        for i in range(n):
            values[i] = -values[i]
    todo = [(0, n - 1)]
    while todo:
        lo, hi = todo.pop()
        if hi - lo > 15:
            mid = (lo + hi) // 2
            if values[order[mid]] < values[order[lo]]:
                order[mid], order[lo] = order[lo], order[mid]
            if values[order[hi]] < values[order[mid]]:
                order[hi], order[mid] = order[mid], order[hi]
            if values[order[mid]] < values[order[lo]]:
                order[mid], order[lo] = order[lo], order[mid]
            pivot = values[order[mid]]
            i, j = lo, hi - 1
            order[mid], order[j] = order[j], order[mid]
            while True:
                i += 1
                j -= 1
                while values[order[i]] < pivot:
                    i += 1
                while values[order[j]] > pivot:
                    j -= 1
                if i >= j:
                    break
                order[i], order[j] = order[j], order[i]
            order[i], order[hi - 1] = order[hi - 1], order[i]
            todo.append((lo, i - 1))
            todo.append((i + 1, hi))
        else:
            for i in range(lo + 1, hi + 1):
                j = i
                idx = order[i]
                while j > lo and values[order[j - 1]] > values[idx]:
                    order[j] = order[j - 1]
                    j -= 1
                order[j] = idx
    return order


def activity_selector(emit, start, finish):
    chosen = fill(len(start))
    emit(chosen)
    last = -1
    for i in rank_order(finish):
        if start[i] >= last:
            chosen[i] = 1
            last = finish[i]
        emit(chosen)


def task_scheduling(emit, deadlines, weights):
    chosen = fill(len(weights))
    emit(chosen)
    t = 0
    for i in rank_order(weights, True):
        if t < deadlines[i]:
            chosen[i] = 1
            t += 1
        emit(chosen)


def split_at(ids):
    i = 0
    while ids[i] == 0:
        i += 1
    return i


def naive_string_matcher(emit, ids, key):
    n = split_at(ids)
    m = len(key) - n
    for s in range(n - m + 1):
        for j in range(m):
            emit(s)
            if key[s + j] != key[n + j]:
                break
        else:
            return
    return n


def kmp_matcher(emit, ids, key):
    n = split_at(ids)
    m = len(key) - n
    prefix = fill(m)
    k = 0
    emit(0)
    for j in range(1, m):
        x = key[n + j]
        while k > 0 and key[n + k] != x:
            k = prefix[k - 1]
            emit(0)
        if key[n + k] == x:
            k += 1
        prefix[j] = k
        emit(0)
    k = s = 0
    for i in range(n):
        if i >= m:
            s += 1
        emit(s)
        while k > 0 and key[n + k] != key[i]:
            k = prefix[k - 1]
            emit(s)
        if key[n + k] == key[i]:
            k += 1
            if k == m:
                return
    return n


def lcs_length(emit, ids, key):
    n = split_at(ids)
    size = len(key)
    b = square(size, -1)
    c = square(size)
    for i in range(n):
        for j in range(n, size):
            if i > 0 and j > n:
                b[i][j] = 0
            elif key[i] == key[j]:
                c[i][j], b[i][j] = 1, 0
            elif i == 0 and j > n and c[i][j - 1] == 1:
                c[i][j], b[i][j] = 1, 2
            else:
                b[i][j] = 1
                if i > 0:
                    c[i][j] = c[i - 1][j]
    while True:
        emit(b)
        changed = False
        # Reverse traversal leaves all dependencies at their previous values.
        for i in range(n - 1, 0, -1):
            for j in range(size - 1, n, -1):
                if key[i] == key[j]:
                    value, direction = c[i - 1][j - 1] + 1, 0
                elif c[i - 1][j] >= c[i][j - 1]:
                    value, direction = c[i - 1][j], 1
                else:
                    value, direction = c[i][j - 1], 2
                b[i][j] = direction
                if value != c[i][j]:
                    changed = True
                    c[i][j] = value
        if not changed:
            return b


def matrix_chain_order(emit, p):
    n = len(p)
    cost = square(n, -1)
    split = square(n)
    # Each valid (i, k, j) is reused over several synchronous rounds.
    products = []
    for i in range(1, n):
        slab = []
        for k in range(i, n - 1):
            pair = p[i - 1] * p[k]
            row = []
            for j in range(k + 1, n):
                row.append(pair * p[j])
            slab.append(row)
        products.append(slab)
    for i in range(1, n):
        cost[i][i] = 0
    while True:
        emit(split)
        changed = False
        for i in range(1, n):
            for j in range(n - 1, i, -1):
                old = best = cost[i][j]
                for k in range(i, j):
                    left, right = cost[i][k], cost[k + 1][j]
                    if left >= 0 and right >= 0:
                        v = left + right + products[i - 1][k - i][j - k - 1]
                        if best < 0 or v < best:
                            best, split[i][j] = v, k
                if best != old:
                    cost[i][j] = best
                    if best != 0 or old > 0:
                        changed = True
        if not changed:
            return split


def optimal_bst(emit, p, q):
    n = len(q)
    cost, weight, root = square(n), square(n), square(n)
    for i in range(n):
        cost[i][i] = weight[i][i] = TICKS[q[i]]
    emit(root)
    for length in range(1, n):
        for i in range(n - length):
            j = i + length
            w = rounded(rounded(weight[i][j - 1] + TICKS[p[j - 1]]) + TICKS[q[j]])
            weight[i][j] = w
            best = -1
            for r in range(i, j):
                t = rounded(rounded(cost[i][r] + cost[r + 1][j]) + w)
                if best < 0 or t < best:
                    best, root[i][j] = t, r
            cost[i][j] = best
        emit(root)


def bfs(emit, source, a):
    n = len(a)
    pi = indices(n)
    depth = fill(n, -1)
    depth[source] = 0
    level = 0
    while True:
        emit(pi)
        changed = False
        for u in range(n):
            if depth[u] == level:
                for v in range(n):
                    if a[u][v] and depth[v] < 0:
                        depth[v] = level + 1
                        pi[v] = u
                        changed = True
        if not changed:
            return
        level += 1


# Walk events: a root starts, an edge pushes a child, a vertex finishes.
ROOT, PUSH, FINISH = 0, 1, 2


def walk(a, roots, transpose=False):
    n = len(a)
    seen = fill(n)
    cursor = fill(n)
    stack = []
    for root in roots:
        if seen[root]:
            continue
        yield ROOT, root, root
        seen[root] = 1
        stack.append(root)
        while stack:
            u = stack[-1]
            for v in range(cursor[u], n):
                edge = a[v][u] if transpose else a[u][v]
                if edge and not seen[v]:
                    cursor[u] = v + 1
                    seen[v] = 1
                    stack.append(v)
                    yield PUSH, u, v
                    break
            else:
                stack.pop()
                yield FINISH, u, u


def dfs(emit, a):
    pi = indices(len(a))
    for event, u, v in walk(a, range(len(a))):
        if event == PUSH:
            pi[v] = u
        emit(pi)
        if event != FINISH:
            emit(pi)


def topological_sort(emit, a):
    links = indices(len(a))
    head = 0
    first = True
    for event, u, v in walk(a, range(len(a))):
        if event == ROOT:
            emit((links, head))
        if event == FINISH:
            if not first:
                links[u] = head
            first = False
            head = u
        emit((links, head))


def strongly_connected_components(emit, a):
    ids = indices(len(a))
    finish = []
    for event, u, v in walk(a, range(len(a))):
        emit(ids)
        if event == FINISH:
            finish.append(u)
        else:
            emit(ids)
    for event, u, v in walk(a, reversed(finish), True):
        if event == ROOT:
            root = u
            emit(ids)
        emit(ids)
        if event == PUSH:
            ids[v] = root


def articulation_points(emit, a):
    low_links(emit, a, fill(len(a)), False)


def bridges(emit, a):
    n = len(a)
    mask = square(n, -1)
    for i in range(n):
        for j in range(n):
            if i == j or a[i][j]:
                mask[i][j] = 0
    low_links(emit, a, mask, True)


def low_links(emit, a, result, edges):
    n = len(a)
    parent = indices(n)
    time = 0
    disc, low, count = fill(n), fill(n), fill(n)
    for root in range(n):
        if disc[root]:
            continue
        u = root
        emit(result)
        while True:
            if not disc[u]:
                time += 1
                low[u] = disc[u] = time
                emit(result)
            # Rescanning earlier neighbors produces additional visible probes.
            for v in range(n):
                if not a[u][v]:
                    continue
                if not disc[v]:
                    parent[v] = u
                    count[u] += 1
                    u = v
                    emit(result)
                    break
                if v != parent[u]:
                    if disc[v] < low[u]:
                        low[u] = disc[v]
                    emit(result)
            else:
                for v in range(n):
                    if parent[v] == u:
                        if low[v] < low[u]:
                            low[u] = low[v]
                        if edges:
                            if low[v] > disc[u]:
                                result[u][v] = result[v][u] = 1
                        elif u != root and low[v] >= disc[u]:
                            result[u] = 1
                if not edges and u == root and count[u] > 1:
                    result[u] = 1
                emit(result)
                if u == root:
                    break
                u = parent[u]


def mst_kruskal(emit, a):
    n = len(a)
    parent = indices(n)
    tree = square(n)
    emit(tree)
    weights, edges = [], []
    for i in range(n):
        for j in range(i + 1, n):
            if a[i][j]:
                weights.append(a[i][j])
                edges.append((i, j))
    for e in rank_order(weights):
        u, v = edges[e]
        emit(tree)
        x = representative(emit, tree, parent, u)
        y = representative(emit, tree, parent, v)
        if x != y:
            tree[u][v] = tree[v][u] = 1
            if x < y:
                parent[x] = y
            else:
                parent[y] = x
        emit(tree)


def representative(emit, tree, parent, u):
    path = []
    while parent[u] != u:
        path.append(u)
        u = parent[u]
        emit(tree)
    for v in path:
        parent[v] = u
    return u


def mst_prim(emit, source, a):
    grow(emit, source, a, False)


def dijkstra(emit, source, a):
    grow(emit, source, a, True)


def tied_min(dist, done, paths):
    # Inactive entries participate in partitioning even though they cannot win.
    keys = dist.copy()
    for i in range(len(dist)):
        if done[i] or dist[i] < 0:
            d = dist[i] if done[i] else 0
            keys[i] = rounded((1000000000 << 62) + d) if paths else 1000000000000 + d
    return rank_order(keys)[0]


def grow(emit, source, a, paths):
    n = len(a)
    pi = indices(n)
    dist = fill(n, -1)
    dist[source] = 0
    done = fill(n)
    emit(pi)
    while True:
        u = -1
        tied = False
        for i in range(n):
            if not done[i] and dist[i] >= 0:
                if u < 0 or dist[i] < dist[u]:
                    u = i
                    tied = False
                elif dist[i] == dist[u]:
                    tied = True
        if tied and n > 16:
            u = tied_min(dist, done, paths)
        if u < 0:
            return
        done[u] = 1
        for v in range(n):
            w = a[u][v]
            if w and not done[v]:
                candidate = rounded(dist[u] + TICKS[w]) if paths else w
                if dist[v] < 0 or candidate < dist[v]:
                    dist[v] = candidate
                    pi[v] = u
        emit(pi)


def bellman_ford(emit, source, a):
    n = len(a)
    pi = indices(n)
    dist = fill(n, -1)
    dist[source] = 0
    while True:
        emit(pi)
        prev = dist.copy()
        changed = False
        for u in range(n):
            if prev[u] < 0:
                continue
            for v in range(n):
                w = a[u][v]
                if w:
                    candidate = rounded(prev[u] + TICKS[w])
                    if dist[v] < 0 or candidate < dist[v]:
                        dist[v] = candidate
                        pi[v] = u
                        changed = True
        if not changed:
            return


def dag_shortest_paths(emit, source, a):
    n = len(a)
    pi = indices(n)
    finish = []
    for event, u, v in walk(a, [source]):
        if event == ROOT:
            emit(pi)
        if event == FINISH:
            finish.append(u)
        emit(pi)
    dist = fill(n, -1)
    dist[source] = 0
    while len(finish) > 1:
        u = finish.pop()
        emit(pi)
        for v in range(n):
            w = a[u][v]
            if w:
                candidate = dist[u] + w
                if dist[v] < 0 or candidate < dist[v]:
                    dist[v] = candidate
                    pi[v] = u
    emit(pi)


def floyd_warshall(emit, a):
    n = len(a)
    pi = []
    dist = []
    for i in range(n):
        pi.append(fill(n, i))
        row = a[i].copy()
        for j in range(n):
            if i != j and not row[j]:
                row[j] = -1
            else:
                row[j] = TICKS[row[j]]
        dist.append(row)
    for k in range(n):
        emit(pi)
        # Nonnegative weights keep pivot row and column unchanged in this pass.
        for i in range(n):
            d = dist[i][k]
            if d >= 0:
                for j in range(n):
                    if dist[k][j] >= 0:
                        t = rounded(d + dist[k][j])
                        if dist[i][j] < 0 or t < dist[i][j]:
                            dist[i][j] = t
                            pi[i][j] = pi[k][j]
    return pi


def cross(x, y, i, j, k):
    return ((x[j] - x[i]) * (y[k] - y[i]) -
            (y[j] - y[i]) * (x[k] - x[i]))


def between(a, b, t):
    return (a <= t and t <= b) or (b <= t and t <= a)


def direction(x, y, i, j, k):
    d = cross(x, y, i, j, k)
    if d != 0:
        return d
    # Collinear decimal points need not be collinear in the generator.
    dx = rounded(TICKS[x[j]] - TICKS[x[i]])
    dy = rounded(TICKS[y[j]] - TICKS[y[i]])
    ex = rounded(TICKS[x[k]] - TICKS[x[i]])
    ey = rounded(TICKS[y[k]] - TICKS[y[i]])
    return rounded(dx * ey) - rounded(dy * ex)


def segments_intersect(emit, x, y):
    for i, j, k, l in ((0, 1, 2, 3), (2, 3, 0, 1)):
        d = direction(x, y, i, j, k)
        e = direction(x, y, i, j, l)
        if d == 0 and between(x[i], x[j], x[k]) and between(y[i], y[j], y[k]):
            return 1
        if e == 0 and between(x[i], x[j], x[l]) and between(y[i], y[j], y[l]):
            return 1
        if (d >= 0 and e >= 0) or (d <= 0 and e <= 0):
            return 0
    return 1


def bottom(x, y):
    b = 0
    for i in range(1, len(x)):
        if y[i] < y[b] or (y[i] == y[b] and x[i] < x[b]):
            b = i
    return b


def graham_scan(emit, x, y):
    hull = fill(len(x))
    emit(hull)
    b = bottom(x, y)
    hull[b] = 1
    emit(hull)
    order = []
    for i in range(len(x)):
        if i != b:
            j = len(order)
            order.append(i)
            while j > 0 and cross(x, y, b, order[j - 1], i) < 0:
                order[j] = order[j - 1]
                j -= 1
            order[j] = i
    emit(hull)
    stack = [b]
    for i in order:
        if len(stack) >= 3:
            while len(stack) >= 2 and cross(x, y, stack[-2], stack[-1], i) <= 0:
                hull[stack.pop()] = 0
                emit(hull)
        hull[i] = 1
        stack.append(i)
        emit(hull)


def jarvis_march(emit, x, y):
    hull = fill(len(x))
    emit(hull)
    u = bottom(x, y)
    while not hull[u]:
        hull[u] = 1
        emit(hull)
        v = 0
        for i in range(len(x)):
            if u == v or (i != u and i != v and cross(x, y, u, v, i) <= 0):
                v = i
            emit(hull)
        u = v


ALGORITHMS = {fn.__name__: fn for fn in (
    activity_selector, articulation_points, bellman_ford,
    bfs, binary_search, bridges,
    bubble_sort, dag_shortest_paths, dfs,
    dijkstra, find_maximum_subarray_kadane, floyd_warshall,
    graham_scan, heapsort, insertion_sort,
    jarvis_march, kmp_matcher, lcs_length,
    matrix_chain_order, minimum, mst_kruskal,
    mst_prim, naive_string_matcher, optimal_bst,
    quickselect, quicksort, segments_intersect,
    strongly_connected_components, task_scheduling, topological_sort,
)}
