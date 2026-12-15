"""Fetch just the audited OAI import closure from the pinned upstream archive."""
from pathlib import Path
import gzip, hashlib, sys, tarfile, urllib.request

rev = "0a7d702ba75db81ba09de7600adeefcd637588c1"
prefix = f"math-{rev}/lean/"
files = {p:h for h,p in (line.split() for line in Path("OAI.sha256").read_text().splitlines())}
assert len(files) == 1266
if len(sys.argv) > 1:
    source = open(sys.argv[1],"rb")
else:
    source = urllib.request.urlopen(f"https://codeload.github.com/openai/math/tar.gz/{rev}")
with source, tarfile.open(fileobj=gzip.GzipFile(fileobj=source),mode="r|") as archive:
    for m in archive:
        if not m.name.startswith(prefix): continue
        name = m.name[len(prefix):]
        if name not in files: continue
        if not m.isfile() or not name.startswith("OAI/") or ".." in name:
            raise ValueError(name)
        data = archive.extractfile(m).read()
        if hashlib.sha256(data).hexdigest() != files.pop(name):
            raise ValueError("Hash mismatch: "+name)
        p = Path(name)
        p.parent.mkdir(parents=True,exist_ok=True)
        if p.exists() and p.read_bytes()!=data: raise ValueError("Local changes: "+name)
        p.write_bytes(data)
        if not files: break
if files: raise RuntimeError(f"Missing {len(files)} modules")
print("Verified all 1266 OAI modules")
