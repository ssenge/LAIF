"""Write Net matrices, without serializing Python objects or compiler state."""
import argparse
import numpy as np


def export(net, path):
    arrays = dict(token=net.token, position=net.position, readout=net.readout,
                  alphabet=np.asarray(net.alphabet, dtype=str), limit=net.limit,
                  version=1, layers=len(net.layers))
    for i, layer in enumerate(net.layers):
        arrays[f"up_{i}"] = layer.up
        arrays[f"down_{i}"] = layer.down
        if layer.head is not None:
            for name in ("q", "k", "v", "o"):
                arrays[f"{name}_{i}"] = getattr(layer.head, name)
    np.savez(path, **arrays)


def text_options(path):
    """Optional I/O settings for custom alphabets and input length limits."""
    with np.load(path, allow_pickle=False) as z:
        return dict(alphabet=tuple(z["alphabet"].tolist()), limit=int(z["limit"]))


if __name__ == "__main__":
    from pathlib import Path
    from isa import assemble
    from net import build

    parser = argparse.ArgumentParser(description="Compile an assembly file to a Net archive")
    parser.add_argument("source", type=Path)
    parser.add_argument("M", type=int)
    parser.add_argument("output")
    args = parser.parse_args()
    export(build(assemble(args.source.read_text(), args.M), args.M), args.output)
