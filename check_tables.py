#!/usr/bin/env python3
"""Check transcriptions in the released TeX against the Python and Lean inputs.

Run python3 check_tables.py ../main.tex from the ancillary directory.
These tests assume the formatting of this version. They read text, never
execute TeX or Lean, and complement the arithmetic in verify.py.
"""
import re
import sys
from pathlib import Path

import verify as v
from verify import require

root = Path(__file__).resolve().parent


def section(s, first, last):
    start = s.index(first)
    return s[start:s.index(last, start)]


def check_base(s):
    table = section(s, "The columns of the following array", r"\end{tabular}")
    require(r"$D$ && $H$ && $V$ && $A$" in table, "path order")
    entries = re.findall(r"\((\d+),(\d+),(\d+),(\d+)\)", table)
    vertices = [tuple(map(int, t)) for t in entries]
    require(vertices == [word for row in v.PATHS for word in row], "path table")
    table = section(s, "\\toprule\n$E_B$", r"\bottomrule")
    for part, expected in zip(table.split(r"\midrule"), (v.EB, v.EN)):
        require(tuple(map(int,re.findall(r"\d+",part))) == expected, "insertions")
    require(table.count(r"\midrule")==1,"insertion labels")
    require(r"$B$ &0&22&8&2&1&33&30&7663" in s and
            r"$N$ &0&13&3&0&0&16&10&7660" in s, "deletion table")
    require(r"$(7663,7660,3,3,3,3)$ in the order $B,N,A,D,H,V$" in s, "profile")
    print("Matched 12 path vertices, 40 insertions, the deletion table and starting weights.")


def check_rules(s):
    groups = re.findall(r"\\labword\{([BNADHV]+)\}",s)
    require(groups == list(v.GROUPS), "separation groups")
    table = section(s, "$a$ & $P_a$", r"\bottomrule")
    expected = [(label, v.S2[label], v.S3[label]) for label in v.LABELS]
    rows = re.findall(r"\$([BNADHV])\$ &\\texttt\{([A-Z ]+)\}&\\texttt\{([A-Z ]+)\}",table)
    require(rows == expected and r"\texttt{"+v.K3["Z"]+"}" in table,"TeX rules")
    rules = (root/"C19/Rules.lean").read_text(encoding="utf8")
    def words(t):
        return ["".join(re.findall("[A-Z]",w)) for w in re.findall(r"!\[([^\]]+)\]",t)]
    for start,end,rule in (("def T2b", "def S2b", v.S2),("def T3c","def S3c",v.S3)):
        raw = re.split(r"\|\s*\.?([A-Z])\s*=>", section(rules,start,end))[1:]
        require(raw[0::2] == list("BNADOHV"),"Lean rule labels")
        for lab,row in zip(raw[0::2],raw[1::2]):
            require(words(row) == rule.get(lab,"").split(),"Lean rule row "+lab)
    require(words(section(rules,"def C3a","def K3a"))==v.K3["Z"].split(),"terminal list")
    sep = section((root/"C19/Foundation.lean").read_text(encoding="utf8"),
                  "def sep : Letter", "lemma sep_symm")
    pairs = set(re.findall(r"\| ([A-Z]), ([A-Z]) => true",sep))
    for a in v.LABELS:
        for b in v.LABELS:
            require(((a,b) in pairs)==v.separated(a,b), "label separation")
    print("Matched the five groups, separation on six labels and all 84 rule entries.")


def check_plan(s):
    raw = section(s, "32&50&22", r"\bottomrule").replace(r"\addlinespace[4pt]","")
    require(tuple(map(int,re.findall(r"\d+",raw)))==v.SPLITS,"block indices")
    require("K(F(1458),F(1458),F(729))" in s,"compact schedule")
    plan = (root/"C19/Plan.lean").read_text(encoding="utf8")
    nodes = dict(re.findall(r"^def (\w+) := (.*)$",plan,re.M))
    require(nodes["p1"]=="start" and nodes["p2"]=="pair p1 p1","base steps")
    require(nodes["compact"]=="finish p1458 p1458 p729","compact terminal")
    for key,value in nodes.items():
        if re.fullmatch(r"p\d+",key) and int(key[1:])>=3:
            n=int(key[1:])
            require(value=="triple "+" ".join("p"+str((n+j)//3) for j in range(3)),
                    "block "+key)
    layer = ["p"+str(n) for n in v.SPLITS]
    for i in range(1,4):
        out=[]
        for j in range(len(layer)//3):
            name=f"t{i}_{j}"
            require(nodes[name]=="triple "+" ".join(layer[3*j:3*j+3]),"triple "+name)
            out.append(name)
        layer=out
    require(nodes["refined"]=="finish "+" ".join(layer),"refined terminal")
    print("Matched 81 indices, the recursion, the three layers and both terminals.")


def check_decimals(s):
    for name,value in (("qrate","9.357270996126314544430392848185"),
                       ("arate","9.357203136654757574763885777183"),
                       ("aprefix","915491702982832787998056139186"),
                       ("lowgap","0.000067859471556969666507071001"),
                       ("highgap","0.000067859471556969666507071003")):
        require("\\newcommand{\\"+name+"}{"+value+"}" in s,"literal "+name)
    for value in ("441524460","847568781","188958459","9.357270873379093",
                  "9.357184200118282","9.357191038554393"):
        require(value in s,"missing numeric entry")
    provenance=(root/"check_source.py").read_text(encoding="utf8")
    digest = re.search(r'SHA = "([a-f0-9]{64})"',provenance)[1]
    require(digest in s,"reference digest")
    print("Matched the decimal constants, prefix, residues and reference digest.")


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 check_tables.py ../main.tex")
    source=Path(sys.argv[1]).read_text(encoding="utf8")
    for test in (check_base,check_rules,check_plan,check_decimals):
        test(source)
    print("PASS")
