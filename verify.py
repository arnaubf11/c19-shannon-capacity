#!/usr/bin/env python3
"""Rebuild the six sets and both substitution trees. Python 3.9+, standard library.

The code is independent of the Lean runtime. The optional --link flag also
compares the data to the literal Lean inputs shipped alongside this file.
All decisions about numerical bounds use integer inequalities.
"""
import argparse
from pathlib import Path
import re
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import prod

LABELS = "BNADHV"
# Each of the following unions must be disjoint and independent.
GROUPS = ("BH", "BV", "NAD", "NAH", "NDV")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def encode(a, b, c, d):
    return ((19*a+b)*19+c)*19+d

def decode(i):
    require(0 <= i < 19**4, "word out of range")
    return tuple(i // q % 19 for q in (6859, 361, 19, 1))

def move(i):
    a, b, c, d = decode(i)
    return encode(18-b, (-a) % 19, (5+c) % 19, 18-d)


# The three induced paths of the paper, in D,H,V,A order.
PATHS = (
    ((17,0,0,0), (18,0,0,0), (0,0,0,0), (1,0,0,0)),
    ((18,17,4,0), (18,18,4,0), (18,0,4,0), (18,1,4,0)),
    ((18,18,17,6), (18,18,18,6), (18,18,0,6), (18,18,1,6)),
)
EB = (13737, 27474, 41211, 54948, 123479, 123490, 123501, 123518,
      123529, 123540, 123567, 123578, 123606, 123617, 123645, 123656,
      123684, 123695, 123723, 123734, 123762, 123773, 123801, 123812,
      130074, 130113, 130152, 130191, 130230, 130269)
EN = (124602, 125305, 126008, 126711, 130022, 130059, 130096, 130133, 130170, 130207)

def ball(i):
    return {encode(*v) for v in product(*[[(a+j)%19 for j in (-1,0,1)] for a in decode(i)])}

def families():
    words = {encode(a,b,c,d) for a,b,c,d in product(range(19),repeat=4)
             if (a+2*b+4*c+8*d)%17 == 0}
    require(len(words)==7666, "starting size")
    f = {k:{encode(*row[j]) for row in PATHS} for j,k in enumerate("DHVA")}
    all_paths = set.union(*f.values())
    require(len(all_paths)==12, "path sizes")
    edges = {frozenset((encode(*u),encode(*v))) for row in PATHS for u,v in zip(row,row[1:])}
    require(edges=={frozenset((i,j)) for i,j in combinations(all_paths,2) if j in ball(i)},
            "induced paths")
    audit = {}
    for tag,raw,added,marks,target in [
        ("B",set(map(move,words)),set(EB),f["H"]|f["V"],{2:22,3:8,4:2,5:1}),
        ("N",words,set(EN),all_paths,{2:13,3:3})]:
        require(len(raw)==7666 and not (raw & added), "disjoint additions")
        require(all(ball(i) & (added|marks)=={i} for i in added), "exception conflicts")
        require(not (added & marks), "exception repeats a path word")
        hits = Counter(y for x in added|marks for y in ball(x) if y in raw)
        require(dict(Counter(hits.values()))==target, "deletion multiplicities")
        audit[tag] = (raw-set(hits),set(hits),added)
        f[tag] = audit[tag][0]|added
        print(tag,"removed",len(hits),"in",sum(hits.values()),"incidences. Added",len(added))
        print("  Counts for multiplicities 1 through 5", tuple(target.get(j,0) for j in range(1,6)))
    return f,audit

def check_input(f):
    # The binary boxes x + {0,1}^4 on the 19-torus intersect exactly for
    # confusable words. A repeated box corner proves a collision, including
    # between the same word used under two labels in the same group.
    require(set(f) == set(LABELS), "labels")
    for group in GROUPS:
        seen = set()
        for lab in group:
            for i in f[lab]:
                choices = [(x, (x+1) % 19) for x in decode(i)]
                for corner in product(*choices):
                    if corner in seen:
                        raise ValueError(f"collision in {group} at {corner}")
                    seen.add(corner)
        require(len(seen) == 7666 * 16, "unexpected union size")
    sizes = {k: len(f[k]) for k in LABELS}
    require(list(sizes.values()) == [7663,7660,3,3,3,3], "profile")
    return sizes

# S2b, S3c and K3a from Buys, Polak and Zuiddam (see README.md).
# A row is the list of input rectangles for a single output family.
S2 = dict(B="AV BB DH", N="AA NN", A="AN BD DV VH", D="DN NA",
          H="HB NV", V="HA NH VD VN")
S3 = dict(B="ABV AHH AVA BBB DAH DHA DNH HAA HAN HHH NHD NVA VAD VDB",
          N="AAD ADA BHD DAB DBH HHA HVH NNN VAA VDH",
          A="ABN AND BNA BVV HDN NAB NDA VNV VVN", D="DNN NDN NND",
          H="BHN HNB NBH", V="AVN DHN HNA NAH NDV NNV NVN VND VNN")
K3 = dict(Z="ABV AHN AVH BAB BDD BHA BNB DAH DDN DNH HBA HHH HVN NBV NHN NVH VBD VBN VVA")

def separated(x, y):
    return x != y and any(x in group and y in group for group in GROUPS)

def check_rule(rule, arity, terminal=False):
    groups = ("Z",) if terminal else GROUPS
    require(set(rule) == set("".join(groups)), "rule output labels")
    require(terminal or set("".join(groups)) == set(LABELS), "uncovered label")
    checks = 0
    for group in groups:
        words = [w for k in group for w in rule[k].split()]
        for w in words:
            require(len(w) == arity and set(w) <= set(LABELS), "invalid row")
        # Use positions. Equal strings in two distinct positions must fail.
        for i,j in combinations(range(len(words)),2):
            u,v=words[i],words[j]
            require(any(separated(x,y) for x,y in zip(u,v)),
                    f"unseparated rows {u}, {v} in {group}")
            checks += 1
    return checks

def apply(rule, *blocks):
    m = sum(length for length, _ in blocks)
    return m, {k: sum(prod(blocks[j][1][lab] for j,lab in enumerate(w))
                      for w in row.split()) for k,row in rule.items()}

# Read this sequence from left to right. Group consecutive triples.
SPLITS = (
    32,50,22,51,90,39,27,38,22,41,74,30,71,131,52,36,65,24,45,68,34,65,116,53,44,62,32,
    24,38,19,51,87,36,17,26,16,48,92,35,95,179,72,43,75,31,39,69,30,69,120,53,36,57,27,
    9,17,14,32,39,21,6,11,8,26,50,18,78,170,50,8,32,7,7,12,6,17,27,12,1,3,14)

def constructions(base, gain):
    double = apply(S2,base,base)
    require(double[0] == 8 and double[1]["B"]+double[1]["V"] == 7666**2+gain,
            "eight-letter check")
    u, w = base, double
    for _ in range(6):
        u = apply(S3,u,u,u)
        w = apply(S3,w,w,w)
    yield apply(K3,w,w,u)

    @lru_cache(None)
    def block(n):
        require(n > 0, "empty block")
        if n == 1:
            return base
        if n == 2:
            return double
        return apply(S3, *(block((n+j)//3) for j in range(3)))
    layer = [block(n) for n in SPLITS]
    require(len(layer) == 81, "initial layer")
    for _ in range(3):
        layer = [apply(S3,*layer[i:i+3]) for i in range(0,len(layer),3)]
    require(len(layer) == 3, "final layer")
    yield apply(K3,*layer)


def enclose(m,d,q,places):
    target = m*10**(places*d)
    require(q**d < target < (q+1)**d, "root interval")
    def dec(v):
        t=str(v)
        return t[:-places]+"."+t[-places:]
    print(d,"rate strictly between",dec(q),"and",dec(q+1))

def check_block(block,d,q,k,digits,residue):
    length,row=block
    m=row["Z"]
    require(length==d, "wrong dimension")
    require(10**(digits-1)<=m<10**digits and m%1000000007==residue, "size check")
    enclose(m,d,q,k)
    return m

def lean_integer(root, path, name):
    # Use short chunks to avoid the interpreter's decimal conversion limit.
    txt=(root/path).read_text(encoding="utf8")
    digits=re.search(r"def "+name+r" : (?:ℕ|Nat) := (\d+)",txt)[1]
    m=0
    for j in range(0,len(digits),1000):
        piece=digits[j:j+1000]
        m=m*10**len(piece)+int(piece)
    return m

def check_lean(f,audit,mc,mr,ma):
    root=Path(__file__).resolve().parent
    data=(root/"C19/Data.lean").read_text(encoding="utf8")
    def values(s):
        return list(map(int,s.split(",")))
    for label in LABELS:
        lit=re.search(r"  \| "+label+r" => \(\(\[([\d, ]+)\]",data)[1]
        w=values(lit)
        if label in audit:
            bulk,cut,extra=audit[label]
            # Reassemble rawB and rawN in the order used by the Lean declarations.
            chunks={k:values(seq) for k,seq in re.findall(
                r"private def (chunk"+label+r"\d+) : List ℕ :=\s*\[([\d,\s]+)\]",data)}
            batches={k:seq.split(", ") for k,seq in re.findall(
                r"def (batch"+label+r"\d+) : List ℕ := \[([^\]]+)\]\.flatten",data)}
            names=re.search(r"def raw"+label+r" : List ℕ := (.+)",data)[1].split(" ++ ")
            raw=[x for b in names for c in batches[b] for x in chunks[c]]
            removed=values(re.search("def cut"+label+r" : List ℕ := \[([\d, ]+)\]",data)[1])
            require(raw==sorted(bulk) and removed==sorted(cut) and w==sorted(extra),"bulk lists")
            w+=raw
        require(sorted(w)==sorted(f[label]), "seed mismatch")
    require(mc==lean_integer(root,"C19/Compact.lean","compactSize"), "compact integer")
    require(mr==lean_integer(root,"C19/Refined.lean","refinedSize"), "refined integer")
    require(ma==lean_integer(root,"Comparison.lean","ahmedSize"), "Ahmed integer")
    print("The six input sets and three exact integers agree with the Lean sources.")

def text_integer(root,name,digits):
    data=(root/name).read_bytes()
    require(len(data)==digits+1 and data[-1:]==b"\n" and data[:-1].isdigit()
            and data[:1]!=b"0","invalid decimal file "+name)
    # This path reads the decimal expansion one digit at a time.
    n=0
    for b in data[:-1]:
        n=10*n+(b-48)
    return n

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--link",action="store_true",help="compare with the Lean and plain-text data")
    args=parser.parse_args()
    f,audit=families()
    sizes=check_input(f)
    print("Five unions checked.",sizes)
    nums=(check_rule(S2,2),check_rule(S3,3),check_rule(K3,3,True))
    require(nums==(115,1082,171), "pair counts")
    print("Rule pair counts",nums)
    require([sum(SPLITS[k:k+27]) for k in (0,27,54)]==[1414,1484,695],"splits")
    print("New profile")
    compact,refined=constructions((4,sizes),9)
    mc=check_block(compact,14580,9357270873379093,15,14160,441524460)
    r=9357270996126314544430392848185
    mr=check_block(refined,14372,r,30,13958,847568781)
    print("Control using the BPZ weights on the same trees")
    old=dict(zip(LABELS,(7664,7661,3,2,2,2)))
    for (d,v),q in zip(constructions((4,old),4),(9357184200118282,9357191038554393)):
        enclose(v["Z"],d,q,15)
    # The uniform certificate for Corollary 5 uses only printed data.
    print("Uniform comparison from 30 leading digits")
    p=915491702982832787998056139186
    L,U=p*10**14343,(p+1)*10**14343
    a=9357203136654757574763885777183
    D=10**(30*14800)
    require(a**14800 < L*D < U*D < (a+1)**14800,"prefix interval")
    require(r-a-1==67859471556969666507071001 and
            r-a+1==67859471556969666507071003,"gap")
    print("Both endpoint powers and both gap endpoints verified.")
    if args.link:
        root=Path(__file__).resolve().parent
        require(mc==text_integer(root,"m_0.txt",14160),"m_0.txt")
        require(mr==text_integer(root,"m.txt",13958),"m.txt")
        ma=text_integer(root,"m_A.txt",14373)
        require(L<=ma<U and ma%1000000007==188958459,"Ahmed prefix or residue")
        print("All three decimal files checked. Residues modulo 1000000007")
        print("  compact",mc%1000000007,"refined",mr%1000000007,"Ahmed",ma%1000000007)
        enclose(ma,14800,a,30)
        check_lean(f,audit,mc,mr,ma)
    print("PASS")

if __name__ == "__main__":
    main()
