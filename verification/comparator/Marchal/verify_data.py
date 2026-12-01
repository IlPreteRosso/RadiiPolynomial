"""Read the portable data and verify their exact reference hashes."""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path
import struct

here=Path(__file__).resolve().parent
root=here.parents[2]
manifest=json.loads((here/"DataManifest.json").read_text())

def unsigneds(blob):
    word=0
    shift=0
    for b in base64.b64decode(blob,validate=True):
        word+=(b & 127)<<shift
        if b<128:
            assert shift==0 or b!=0
            yield word
            word=shift=0
        else:
            shift+=7
            assert shift<133
    assert shift==0

def signed(n):
    return (n>>1) ^ -(n&1)

def near_text(blob):
    values=iter(unsigneds(blob))
    k=0
    for p in values:
        k+=signed(p)
        assert k>=0
        a,b=signed(next(values)),signed(next(values))
        i,r=divmod(k,286*101)
        j,n=divmod(r,101)
        yield f"{i}\t{j}\t{n}\t{a:x}\t{b:x}\n".encode("ascii")

def dyadic_hashes(blob,width):
    a,b=sha256(),sha256()
    count=0
    values=iter(unsigneds(blob))
    for x in values:
        r,i=signed(x),signed(next(values))
        a.update(f"{r}\t{i}\n".encode("ascii"))
        b.update(f"{r<<(80-width)}\t{i<<(80-width)}\n".encode("ascii"))
        count += 1
    return count,a.hexdigest(),b.hexdigest()

def expected_author(file,width,count):
    offset=int(file.stem.rsplit("-",1)[1])*32
    flat=[(0,0)]*count
    for line in file.read_text().splitlines():
        i,j,n,a,b=line.split("\t")
        key=((int(i)-offset-1)*286+(int(j)-1))*21+int(n)
        result=[]
        for word in (a,b):
            value=struct.unpack(">d",int(word,16).to_bytes(8,"big"))[0]
            p,q=value.as_integer_ratio()
            actual=(2*p*(1<<80)+q)//(2*q)
            if width<80:
                k=80-width
                actual=(actual+(1<<(k-1)))//(1<<k)
            result.append(actual)
        flat[key]=tuple(result)
    h=sha256()
    for x,y in flat:
        h.update(f"{x}\t{y}\n".encode("ascii"))
    return h.hexdigest()

def verify(author):
    for rel,row in sorted(manifest.items()):
        p=root/rel
        blob=p.read_bytes()
        assert len(blob)==row["bytes"] and sha256(blob).hexdigest()==row["sha256"],rel
        code=row["codec"]
        if code=="signed base-128 dyadic pairs":
            first,mid,last=dyadic_hashes(blob,row["bits"])
            assert first==row["entries"] and mid==row["dyadic_pairs_sha256"] and last==row["grid80_pairs_sha256"],rel
        elif code=="base-128 signed delta/integers decoded to shard TSV":
            h=sha256()
            for original in near_text(blob):
                h.update(original)
            assert h.hexdigest()==row["author_archive_sha256"],rel
        else:
            assert code=="literal" and row["author_archive_sha256"]==row["sha256"],rel
        if author is not None:
            source=author/row["author_archive"]
            assert sha256(source.read_bytes()).hexdigest()==row["author_archive_sha256"],source
            if code=="signed base-128 dyadic pairs":
                assert expected_author(source,row["bits"],row["entries"])==row["dyadic_pairs_sha256"],source
    print(f"Verified {len(manifest)} packaged data files.")

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--author-root",type=Path)
    verify(p.parse_args().author_root)
