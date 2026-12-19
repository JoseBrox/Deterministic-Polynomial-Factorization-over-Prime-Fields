#!/usr/bin/env python3
"""Generate the two reading volumes from the shared companion sources.

No proof text is silently discarded. Only the original document-level
part headings, page breaks and running headers are replaced. Structural
headings may be repeated when a section is split between the volumes;
mathematical labels have a single owner.
"""
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import json
import re

P = Path(__file__).resolve().parent
HEAD = re.compile(r"(?m)^\\(section|subsection|subsubsection)\{")
LABEL = re.compile(r"\\label\{([^}]+)\}")
REF = re.compile(r"\\(?:ref|eqref|autoref|pageref|nameref)\{([^}]+)\}")
THM = re.compile(r"\\begin\{(theorem|lemma|proposition|corollary|definition|remark)\}")
ENV = re.compile(r"\\(begin|end)\{([^{}]+)\}")
OPTION = "\n\\paragraph{Optional variants of the moving-map construction.}"

@dataclass
class Unit:
    key: str
    depth: int
    title: str
    body: str
    heading: str
    count: int

def after_group(s, i):
    level = 1
    while i < len(s) and level:
        if s[i] in "{}" and s[i-1] != "\\":
            level += 1 if s[i] == "{" else -1
        i += 1
    if level:
        raise ValueError("unclosed heading")
    return i

def check_balanced(text, key):
    # All selected units must begin and end outside LaTeX environments.
    text = re.sub(r"(?m)(?<!\\)%[^\n]*", "", text)
    stack = []
    for sign, name in ENV.findall(text):
        if sign == "begin":
            stack.append(name)
        elif not stack or stack.pop() != name:
            raise ValueError(("environment across boundary", key, name))
    if stack:
        raise ValueError(("unclosed environment", key, stack))

def split_sources():
    master = (P / "complete-companion.tex").read_text()
    order = re.findall(r"\\input\{(companion/[^}]+)\}", master)
    result = []
    section = sub = subsub = count = 0
    pretext = {}
    prefix = "R"
    for src in order:
        if src.endswith("/references"):
            continue
        if src.endswith("/finite-geometry"):
            section = sub = subsub = 0
            prefix = ""
        s = (P / (src + ".tex")).read_text()
        if src.endswith("/arithmetic-ledger"):
            tail = r"\clearpage\runningversion{References}\phantomsection\addcontentsline{toc}{section}{References}"
            assert s.rstrip().endswith(tail)
            s = s.rstrip()[:-len(tail)]
        marks = list(HEAD.finditer(s))
        assert marks, src
        pretext[src] = s[:marks[0].start()]
        recovered = []
        for j,m in enumerate(marks):
            end = after_group(s, m.end())
            heading = s[m.start():end]
            body = s[end:marks[j+1].start() if j+1 < len(marks) else len(s)]
            depth = {"section":1,"subsection":2,"subsubsection":3}[m[1]]
            if depth == 1: section += 1; sub = subsub = count = 0
            if depth == 2: sub += 1; subsub = 0
            if depth == 3: subsub += 1
            key = prefix + str(section)
            if depth > 1: key += "." + str(sub)
            if depth > 2: key += "." + str(subsub)
            main, mark, extra = body.partition(OPTION)
            if mark:
                assert key == "15", key
            check_balanced(main,key)
            result.append(Unit(key, depth, s[m.end():end-1], main, heading,count))
            count += len(THM.findall(main))
            if mark:
                check_balanced(mark+extra,key+".extra")
                result.append(Unit(key+".extra", 0, "Conditional variants", mark+extra,"",count))
                count += len(THM.findall(mark+extra))
            recovered.append(heading+main+mark+extra)
        assert pretext[src]+"".join(recovered)==s,src
    return result, pretext

def member(key, prefixes):
    return any(key == p or key.startswith(p+".") for p in prefixes)

def numbered_heading(unit):
    key, depth = unit.key, unit.depth
    n = key.lstrip("R").split(".")
    if depth == 1:
        shown = r"R\arabic{section}" if key.startswith("R") else r"\arabic{section}"
        ident = r"current.\arabic{section}" if key.startswith("R") else r"\arabic{section}"
        return (rf"\renewcommand{{\thesection}}{{{shown}}}"+"\n"+
                rf"\renewcommand{{\theHsection}}{{{ident}}}"+"\n"+
                rf"\setcounter{{section}}{{{int(n[0])-1}}}"+"\n"+unit.heading+"\n")
    counter = "subsection" if depth == 2 else "subsubsection"
    return rf"\setcounter{{{counter}}}{{{int(n[depth-1])-1}}}"+"\n"+unit.heading+"\n"

def main():
    units, pretext = split_sources()
    spec=json.loads((P/"companion-selection.json").read_text())
    content={u.key:u for u in units}
    assert len(content)==len(units)
    owners={}
    for u in units:
        for label in LABEL.findall(u.body):
            assert label not in owners,label
            owners[label]=u.key
    # Retain the bibliography in both editions. Original part identifiers
    # belong to the main volume, as do the attached explanatory paragraphs.
    original_parts={label for pre in pretext.values() for label in LABEL.findall(pre)}
    allrefs={label for u in units for label in REF.findall(u.body)}
    assert allrefs <= set(owners)|original_parts, sorted(allrefs-set(owners)-original_parts)
    chosen={u.key for u in units if member(u.key,spec["main_prefixes"])}
    exclusions=set(spec["exclude_from_seeds"])
    assert exclusions<=set(content)
    chosen-=exclusions
    # Each retained proof includes the owners of its explicit references.
    # A bibliographic reference to a comparison is not a proof prerequisite.
    intentionally_external=set(spec["comparison_references"])
    assert intentionally_external <= set(owners)
    while True:
        added={owners[label] for k in chosen for label in REF.findall(content[k].body)
               if label in owners and label not in intentionally_external}
        if added <= chosen:
            break
        chosen |= added
    assert "15.extra" not in chosen
    assert chosen and len(chosen)<len(units)
    margins={}
    for u in units:
        n=u.key.lstrip("R").split(".")[0]
        if n=="1" and not u.key.startswith("R"):
            margins[u.key]=r"\part{Foundations and recursive factorization}\label{part:foundations242}"
        elif n=="61":
            margins[u.key]=r"\part{Arithmetic complexity and normalization}\label{part:proof242}"
        elif n=="64":
            margins[u.key]=r"\part{Auxiliary fields and primary subgroups}"
    opening={u.key for u in units if u.key in margins and u.depth==1}
    def write(which, keys):
        began=set(); out=[]
        for u in units:
            if u.key not in keys:
                continue
            if which=="main" and u.key in opening:
                out.append(margins[u.key]+"\n")
                if u.key=="61":
                    original=pretext["companion/arithmetic-ledger"]
                    out.append(original.split("\n",1)[1]+"\n")
            parts=u.key.split(".")
            for j in range(1,len(parts)+1):
                parent=".".join(parts[:j])
                h=content.get(parent)
                if h and h.depth and parent not in began:
                    out.append(numbered_heading(h))
                    began.add(parent)
            out.append(rf"\setcounter{{theorem}}{{{u.count}}}"+"\n"+u.body)
        out.append("\n\\input{companion/references}\n")
        return "".join(out)
    secondary=set(content)-chosen
    dest=P/".companion-edition"
    dest.mkdir(exist_ok=True)
    (dest/"main-body.tex").write_text(write("main",chosen))
    (dest/"alternatives-body.tex").write_text(write("alternatives",secondary))
    summary={"main":[u.key for u in units if u.key in chosen],
             "alternatives":[u.key for u in units if u.key in secondary],
             "main_explicit_comparisons_to_alternatives":sorted(
                 {lab for k in chosen for lab in REF.findall(content[k].body)
                  if lab in owners and owners[lab] in secondary}),
             "label_count":len(owners)+len(original_parts)}
    (dest/"selection-report.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(f"{len(chosen)} main units; {len(secondary)} supplementary units; {summary['label_count']} cross-reference labels")

if __name__=="__main__":
    main()
