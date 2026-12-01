"""Check the frozen inputs against their expanded archive hashes."""
import base64
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import struct

here = Path(__file__).resolve().parent
root = here.parents[3]
manifest = json.loads((here / "DataManifest.json").read_text())
grid = 2**82
degree = 20

def sha(data):
    return sha256(data).hexdigest()

def varint(x):
    out = bytearray()
    while x >= 128:
        out.append(128 | x % 128)
        x //= 128
    out.append(x)
    return out

def archive_sparse(data, dim, label):
    assert data.startswith(b"reflect:")
    bits = iter(base64.b64decode(data[8:], validate=True))
    def unsigned():
        total, power = 0, 1
        while (c := next(bits)) >= 128:
            total += (c - 128) * power
            power *= 128
        return total + c * power

    def integer():
        t = unsigned()
        return -1 - t // 2 if t % 2 else t // 2

    def reflect(i):
        if i >= 1206:
            return i
        level, off = divmod(i,603)
        k,j = divmod(off,3)
        return level*603+(200-k)*3+j

    cols = []
    for j in range(dim):
        m = reflect(j)
        if j <= m:
            col = []
            row = -1
            for _ in range(unsigned()):
                row += unsigned()
                col.append((row, integer(), integer()))
            assert row < dim
        else:
            col = sorted((reflect(i), a, -b) for i,a,b in cols[m])
        cols.append(col)
    assert next(bits, None) is None
    out = bytearray(b"NSAI1" + struct.pack("<IIQ", label, dim, 2**32))
    for col in cols:
        out += varint(len(col))
        row = -1
        for i,a,b in col:
            out += varint(i-row)
            out += varint(2*abs(a)-int(a<0))
            out += varint(2*abs(b)-int(b<0))
            row = i
    return bytes(out)

def binary64_text(raw):
    out = []
    for (f,) in struct.iter_unpack("<d",raw):
        numerator, denominator = f.as_integer_ratio()
        scaled, rem = divmod(numerator*2**104, denominator)
        assert rem == 0
        out.append(f"{scaled:x}\n")
    return "".join(out).encode("ascii")

def bounds(a,b):
    return a*grid//1, -((-b*grid)//1)

def point(x):
    return bounds(x,x)

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def sub(a,b):
    return a[0]-b[1], a[1]-b[0]

def mul(a,b):
    products = [i*j for i in a for j in b]
    return min(products)//grid, -((-max(products))//grid)

def conv(a,b,n):
    out = (0,0)
    for j in range(n+1):
        out = add(out,mul(a[j],b[n-j]))
    return out

def row(x,n):
    X,Y,Z = x
    return (
        mul(point(10),sub(Y[n],X[n])),
        sub(sub(mul(point(28),X[n]),Y[n]),conv(X,Z,n)),
        sub(conv(X,Y,n),mul(point(Fraction(8,3)),Z[n])),
    )

def var_row(x,v,n):
    X,Y,Z = x
    a,b,c = v
    return (
        mul(point(10),sub(b[n],a[n])),
        sub(sub(sub(mul(point(28),a[n]),b[n]),conv(Z,a,n)),conv(X,c,n)),
        sub(add(conv(Y,a,n),conv(X,b,n)),mul(point(Fraction(8,3)),c[n])),
    )

def integrate(init,time,rhs):
    value = [[a] for a in init]
    for n in range(degree):
        f = mul(time,point(Fraction(1,n+1)))
        a = rhs(value,n)
        for coords,c in zip(value,a):
            coords.append(mul(f,c))
    return value

def jet_hash(nodes):
    h = sha256()
    step = Fraction(2369116089087878,10**15*160)
    step_error = Fraction(1,10**7*160)
    node_error = Fraction(1,10**5)
    def archive(v):
        for column in zip(*v):
            for a,b in column:
                h.update(f"{a} {b}\n".encode("ascii"))

    for xyz in struct.iter_unpack("<3d",nodes):
        x = tuple(map(Fraction,xyz))
        archive(integrate([point(c) for c in x],point(step),row))
        H = bounds(step-step_error,step+step_error)
        X = integrate([bounds(c-node_error,c+node_error) for c in x],H,row)
        archive(X)
        for j in range(3):
            V = integrate([point(int(i==j)) for i in range(3)],H,
                          lambda value,n: var_row(X,value,n))
            archive(V)
    return h.hexdigest()

def verify():
    nodes = None
    jet = None
    for entry in manifest:
        codec = entry["encoding"]
        if codec == "Lean reconstructed dyadic jets":
            jet = entry["accepted_literal_sha256"]
            continue
        data = (root / entry["path"]).read_bytes()
        assert len(data) == entry["bytes"] and sha(data) == entry["sha256"], entry["path"]
        if codec == "reflected sparse columns":
            decoded = archive_sparse(data,entry["dimension"],entry["label"])
            assert sha(decoded) == entry["expanded_sha256"],entry["path"]
            accepted = decoded[21:].hex().encode("ascii")
        elif codec == "exact little-endian binary64":
            decoded = base64.b64decode(data,validate=True)
            assert sha(decoded)==entry["expanded_sha256"],entry["path"]
            if entry["archive"] == "nodes-160.f64le":
                nodes = decoded
            accepted = binary64_text(decoded)
        else:
            assert codec == "literal"
            accepted = data
        assert sha(accepted) == entry["accepted_literal_sha256"],entry["path"]
    assert nodes is not None and jet_hash(nodes)==jet
    print(f"Verified {len(manifest)} tracked or reproducible numerical inputs.")

if __name__ == "__main__":
    verify()
