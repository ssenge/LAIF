"""Enumerate the labelled winner matrices of Section 6."""
from itertools import product

names = range(5)
bits = [1 << i for i in names]
# Store one bit mask per anchor, hence one per column of M.
rows = [[m for m in range(32) if not m & bit] for bit in bits]


def choices(row):
    """Possible (immediate, constant) masks required at this anchor."""
    size = bin(row).count("1")
    if size < 2:
        return [(0, 0)]
    if size == 2:
        return [(row, 0)]
    return [(row if size == 3 else row ^ bit, row ^ bit)
            for bit in bits if row & bit]


options = [choices(row) for row in range(32)]


def feasible(matrix, index=0, immediate=0, constant=0):
    if index == 5:
        return True
    for new_i, new_c in options[matrix[index]]:
        if new_i & constant or new_c & immediate:
            continue
        if feasible(matrix, index + 1, immediate | new_i, constant | new_c):
            return True
    return False


def reverse(matrix):
    return tuple(sum(b for b, row in zip(bits, matrix)
                     if b != a and not row & a) for a in bits)


total = survivors = 0
for matrix in product(*rows):
    total += 1
    if not feasible(matrix):
        continue
    opposite = reverse(matrix)
    if not feasible(opposite):
        continue
    survivors += 1
    assert all(bin(row).count("1") == 2 for row in matrix)
    assert all(sum(bool(row & bit) for row in matrix) == 2 for bit in bits)

assert total == 2 ** 20 and survivors == 216
print(total, "matrices,", survivors, "survivors")
