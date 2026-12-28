# Case trees without the multipliers: one line per leaf, [number of steps shared with the leaf before, the other steps...]. usage: pack.py out_dir cert.gz [...]
import sys, gzip, json, lzma, os
def unpack(f):
    p = []
    for l in lzma.open(f, 'rt'): k, *s = json.loads(l); p = p[:k]+s; yield p
if __name__ == '__main__':
    for f in sys.argv[2:]:
        g = os.path.join(sys.argv[1], os.path.basename(f)[:-3]+'.xz'); old = []
        with lzma.open(g, 'wt') as o:
            for l in gzip.open(f, 'rt'):
                p = json.loads(l)[0]; k = 0
                while k < min(len(p), len(old)) and p[k] == old[k]: k += 1
                o.write(json.dumps([k]+p[k:], separators=(',', ':'))+'\n'); old = p
        n = 0
        for a, l in zip(unpack(g), gzip.open(f, 'rt'), strict=True): assert a == json.loads(l)[0]; n += 1
        print(os.path.basename(g), n, 'leaves', os.path.getsize(f), '->', os.path.getsize(g), flush=True)
