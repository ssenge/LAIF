"""Shortest paths with at most k edges: n + m + 2 leaky integrate-and-fire neurons, 5m + 3 synapses, time 8L.
A general simulator runs the network. All firing times are compared with the values of the Bellman-Ford recursion."""
import random, sys

INF = float('inf')


def simulate(threshold, decay, synapses, start, end):
    """Voltage: v <- v - decay * v + input; spike and reset to 0 if v > threshold. A spike at time t acts at time t + delay."""
    N = len(threshold); out = [[] for _ in range(N)]
    for i, j, w, d in synapses:
        assert d >= 2; out[i].append((j, w, d))
    volt, fire, inp = [0] * N, [[] for _ in range(N)], [dict() for _ in range(end + 1)]
    now, low = list(start), 0
    for t in range(end + 1):
        if t:
            now = []
            for j in range(N):
                volt[j] += -decay[j] * volt[j] + inp[t].get(j, 0)
                if volt[j] > threshold[j]: volt[j] = 0; now.append(j)
            low = min(low, min(volt))
        for i in now:
            fire[i].append(t)
            for j, w, d in out[i]:
                if t + d <= end: inp[t + d][j] = inp[t + d].get(j, 0) + w
    return fire, low


def build(n, edges, k):
    """Vertex 0 is the source, no edge enters it. Neurons: vertices 0..n-1, edges n..n+m-1, input I, counter Y."""
    m = len(edges); I, Y = n + m, n + m + 1
    threshold = [.5] * (n + m + 1) + [k + .5]
    decay = [1] * n + [0] * m + [1, 0]
    syn = [(0, 0, 1, 4), (0, Y, 1, 2), (Y, 0, -1, 2)]
    for i, (u, v, l) in enumerate(edges):
        e = n + i
        syn += [(u, e, 1, 8 * l - 6), (e, v, 1, 2), (v, e, -1, 2), (e, e, 1, 4), (I, e, -1, 2)]
    return threshold, decay, syn, [0, I]


def distances(n, edges, k):
    D = [[0] + [INF] * (n - 1)]
    for _ in range(k):
        d = D[-1][:]
        for u, v, l in edges: d[v] = min(d[v], D[-1][u] + l)
        D.append(d)
    return D


def check(n, edges, k):
    D = distances(n, edges, k); top = max(x for d in D for x in d if x < INF)
    net = build(n, edges, k); m = len(edges)
    assert len(net[0]) == n + m + 2 and len(net[2]) == 5 * m + 3
    fire, low = simulate(*net, 8 * top + 4 * k + 20)
    for v in range(n):
        assert fire[v] == [4 * r + 8 * D[k - r][v] for r in range(k + 1) if D[k - r][v] < INF], (edges, k, v)
    assert sum(map(len, fire)) <= (k + 1) * (n + m) + 2 and low >= -k - 2
    return sum(D[k][v] > distances(n, edges, n)[n][v] for v in range(n))


if __name__ == "__main__":
    random.seed(1); runs = int(sys.argv[1]) if len(sys.argv) > 1 else 1500; strict = 0
    for _ in range(runs):
        n = random.randint(2, 9); U = random.choice([1, 3, 12]); p = random.choice([.2, .4, .8])
        E = [(u, v, random.randint(1, U)) for u in range(n) for v in range(1, n) if u != v and random.random() < p]
        strict += check(n, E, random.randint(1, n + 1))
    print(runs, "random graphs: all firing times agree; vertices with a longer path because of the bound k:", strict)
    # parallel edges, and a long path of short edges beside heavy shortcuts
    check(2, [(0, 1, 5), (0, 1, 2), (0, 1, 2)], 1)
    n = 60; E = [(i, i + 1, 1) for i in range(n - 1)] + [(i, j, 3 * (j - i)) for i in range(n) for j in range(i + 2, n, 5)]
    for k in (1, 7, 30, 59): check(n, E, k)
    print("path with shortcuts, n = 60, k = 1, 7, 30, 59: agree")
