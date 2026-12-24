"""Stream the STL-10 archive (nothing but the result is written) and store 64 px images:
the first 25000 unlabelled, 5000 train and 8000 test images. Usage: python stl10_64.py OUT.npz"""
import sys, tarfile, urllib.request
import numpy as np, torch, torch.nn.functional as F
torch.set_num_threads(1)
B = 3 * 96 * 96; want = {"unlabeled_X.bin": ("unl", 25000), "train_X.bin": ("xtr", 5000), "test_X.bin": ("xte", 8000), "train_y.bin": ("ytr", 0), "test_y.bin": ("yte", 0)}
def images(f, n):
    out = []
    for i in range(0, n, 500):
        b = f.read(500 * B); assert len(b) == 500 * B
        x = torch.from_numpy(np.frombuffer(b, np.uint8).reshape(-1, 3, 96, 96).transpose(0, 1, 3, 2).copy()).float()   # stored column by column
        out.append(F.interpolate(x, size=64, mode="bilinear", antialias=True, align_corners=False).round().clamp(0, 255).byte().numpy())
    return np.concatenate(out)
got = {}
r = urllib.request.urlopen("https://ai.stanford.edu/~acoates/stl10/stl10_binary.tar.gz", timeout=120)
with tarfile.open(fileobj=r, mode="r|gz") as t:
    for m in t:
        name = m.name.split("/")[-1]
        if not m.isfile() or name not in want: continue
        k, n = want[name]; f = t.extractfile(m); got[k] = images(f, n) if n else np.frombuffer(f.read(), np.uint8) - 1
        print(name, got[k].shape, flush=True)
        if len(got) == len(want): break
assert set(got) == {"unl", "xtr", "xte", "ytr", "yte"} and got["unl"].shape == (25000, 3, 64, 64)
assert len(got["ytr"]) == 5000 and len(got["yte"]) == 8000 and got["ytr"].max() == 9 and np.bincount(got["yte"]).tolist() == [800] * 10
np.savez(sys.argv[1], **got); print("saved")
