"""Optional provenance check. Compare the Lean literal against Ahmed's pinned GitHub file."""
import hashlib
import re
import sys
import urllib.request
from pathlib import Path

URL = ("https://raw.githubusercontent.com/mustafa-sec/shannon-capacity-odd-cycles/"
       "1fe5dbb8e086229fd2dbcbf383cf03e8f468fb68/lean/c19/Record.lean")
SHA = "7ea55856e04353c255391463f168a574fed17e6c1dea26503db9369a787b50ad"
if len(sys.argv) > 1:
    src = Path(sys.argv[1]).read_bytes()
else:
    with urllib.request.urlopen(URL, timeout=40) as response:
        src = response.read()
if hashlib.sha256(src).hexdigest() != SHA:
    raise SystemExit("The reference file hash does not match.")
ours = Path(__file__).with_name("Comparison.lean").read_text(encoding="utf8")
a = re.search(r"def cardinal : Nat := (\d+)", src.decode("utf8"))
b = re.search(r"def ahmedSize : ℕ := (\d+)", ours)
if not a or not b or a[1] != b[1] or len(b[1]) != 14373:
    raise SystemExit("Cardinalities do not match.")
if Path(__file__).with_name("m_A.txt").read_bytes() != a[1].encode("ascii")+b"\n":
    raise SystemExit("m_A.txt does not match.")
if not re.search(r"theorem record\s*:\s*\(∃ code : Fin cardinal → Fin 14800 → Fin 19", src.decode("utf8")):
    raise SystemExit("Check the source dimensions.")
print("PASS. Reference SHA-256", SHA)
print("All 14,373 digits match both m_A.txt and Comparison.lean. Length 14800, alphabet size 19.")
