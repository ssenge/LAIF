"""PlanBench replay using sets of grounded predicates parsed from prose."""

import re


def statements(q):
    final = q.rsplit("[STATEMENT]", 1)[1]
    initial, goal = re.search(
        r"As initial conditions I have that, (.*?)\.\s*My goal is to have that (.*?)\.",
        final,
    ).groups()
    return [re.split(", | and ", s) for s in (initial, goal)]


def parse(templates, s):
    for pred, template in templates.items():
        match = re.fullmatch(template.replace("@", r"(\w+)"), s)
        if match:
            return (pred, *match.groups())
    raise ValueError(s)


BW_FACTS = dict(
    clear="the @ block is clear",
    empty="the hand is empty",
    on="the @ block is on top of the @ block",
    table="the @ block is on the table",
)
BW_OPS = dict(
    pick="pick up the @ block",
    put="put down the @ block",
    stack="stack the @ block on top of the @ block",
    unstack="unstack the @ block from on top of the @ block",
)
MYSTERY_FACTS = dict(
    clear="province object @",
    table="planet object @",
    empty="harmony",
    on="object @ craves object @",
)
MYSTERY_OPS = dict(
    pick="attack object @",
    put="succumb object @",
    stack="overcome object @ from object @",
    unstack="feast object @ from object @",
)
LOG_FACTS = dict(at="@ is at @", airport="@ is an airport", city="@ is in the city @")
LOG_OPS = dict(
    load="load @ into @ at @",
    unload="unload @ from @ at @",
    drive="drive @ from @ to @ in @",
    fly="fly @ from @ to @",
)


def replay(domain, q, answer):
    lines = answer.split("\n")
    assert lines.pop() == "[PLAN END]"
    facts, ops = {
        "blocksworld": (BW_FACTS, BW_OPS),
        "mystery_blocksworld": (MYSTERY_FACTS, MYSTERY_OPS),
        "logistics": (LOG_FACTS, LOG_OPS),
    }[domain]
    initial, goal = statements(q)
    state = {parse(facts, s) for s in initial}
    for line in lines:
        op, x, *args = parse(ops, line)
        if op in ("pick", "unstack", "stack", "put"):
            assert x not in args
            free = {("empty",), ("clear", x)}
            held = {("held", x)}
            if args:
                (y,) = args
                free.add(("on", x, y))
                held.add(("clear", y))
            else:
                free.add(("table", x))
            remove, add = (free, held) if op in ("pick", "unstack") else (held, free)
        elif op in ("load", "unload"):
            vehicle, loc = args
            assert x.startswith("package_") and vehicle.startswith(
                ("truck_", "airplane_")
            )
            assert ("at", vehicle, loc) in state
            remove, add = {("at", x, loc)}, {("in", x, vehicle)}
            if op == "unload":
                remove, add = add, remove
        else:
            src, dst = args[:2]
            if op == "fly":
                assert (
                    x.startswith("airplane_")
                    and {("airport", src), ("airport", dst)} <= state
                )
            else:
                city = args[2]
                assert (
                    x.startswith("truck_")
                    and {("city", src, city), ("city", dst, city)} <= state
                )
            remove, add = {("at", x, src)}, {("at", x, dst)}
        assert remove <= state, (line, remove - state)
        state.difference_update(remove)
        state.update(add)
    missing = {parse(facts, s) for s in goal} - state
    assert not missing, missing
