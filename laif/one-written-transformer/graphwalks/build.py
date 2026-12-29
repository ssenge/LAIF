"""Write the network for GraphWalks, graphwalks.npz (650 MB). Run in this folder: python build.py"""

from pathlib import Path
import comp, export, isa, net

LIMIT = 1_800_000
c = comp.Compiler()
c.free = LIMIT + 2
p = c.compile(Path("graphwalks_prog").read_text())
assert c.M <= isa.RADIX
export.export(net.build(isa.Program(p.code, p.output, LIMIT), c.M), "graphwalks.npz")
