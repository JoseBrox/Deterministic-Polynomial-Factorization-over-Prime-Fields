#!/usr/bin/env python3
"""Regenerate the public Lean blueprint from its single status manifest."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import textwrap

ROOT = Path(__file__).resolve().parent
STYLES = {
    "checked": ("Kernel checked", "#DCFCE7", "#15803D"),
    "draft": ("Draft, not checked", "#FEF3C7", "#A16207"),
    "open": ("Open", "#F1F5F9", "#64748B"),
    "assumption": ("Named hypothesis", "#DBEAFE", "#1D4ED8"),
}


def read_manifest():
    data = json.loads((ROOT / "blueprint.json").read_text())
    if data["schema_version"] != 1:
        raise ValueError("Unsupported blueprint schema")
    pieces = data["pieces"]
    by_id = {}
    for p in pieces:
        name, status = p["id"], p["status"]
        if not re.fullmatch(r"[AP][0-9]+", name) or name in by_id:
            raise ValueError(f"Bad or duplicate piece ID: {name}")
        if (status not in STYLES or (name.startswith("A") != (status == "assumption"))
                or (status == "assumption" and p["depends_on"])):
            raise ValueError(f"Bad status or assumption dependencies: {name}")
        if status == "checked":
            if not p.get("source") or not re.fullmatch(r"[0-9a-f]{40}", p.get("evidence", "")):
                raise ValueError(f"Missing checked source or pinned evidence: {name}")
        by_id[name] = p

    def visit(name, ancestry):
        if name in ancestry:
            raise ValueError(f"Dependency cycle at {name}")
        if name not in by_id:
            raise ValueError(f"Unknown dependency: {name}")
        for dep in by_id[name]["depends_on"]:
            visit(dep, ancestry | {name})

    for p in pieces:
        visit(p["id"], set())
        if p["status"] == "checked":
            if any(by_id[dep]["status"] not in ("checked", "assumption") for dep in p["depends_on"]):
                raise ValueError(f"Checked node has unchecked prerequisites: {p['id']}")
    return pieces


def make_graph(pieces, count):
    legend = "".join(
        f'<TD BGCOLOR="{fill}" COLOR="{border}" BORDER="1">'
        f'<FONT POINT-SIZE="11">{label}</FONT></TD>'
        for label, fill, border in STYLES.values()
    )
    header = (
        '<TABLE BORDER="0" CELLBORDER="0" CELLSPACING="6" CELLPADDING="6">'
        f'<TR><TD COLSPAN="4"><B>Lean blueprint · {count} proof pieces checked</B>'
        '<BR/><FONT POINT-SIZE="12">Arrows run from prerequisite to dependent</FONT></TD></TR>'
        f'<TR>{legend}</TR></TABLE>'
    )
    lines = [
        "digraph LeanBlueprint {",
        '  graph [rankdir=TB, bgcolor="#FFFFFF", fontname="DejaVu Sans",',
        '         fontsize=19, labelloc=t, pad=0.25, nodesep=0.24, ranksep=0.48,',
        f"         label=<{header}>];",
        '  node [shape=box, style="rounded,filled", fontname="DejaVu Sans",',
        '        fontsize=11, fontcolor="#0F172A", margin="0.13,0.10"];',
        '  edge [color="#64748B", arrowsize=0.60, penwidth=1.1];',
    ]
    for p in pieces:
        _, fill, border = STYLES[p["status"]]
        title_lines = textwrap.wrap(p["title"], width=23)
        label_lines = [p["id"]] + title_lines
        lab = json.dumps("\n".join(label_lines), ensure_ascii=False)
        lines.append(f'  {p["id"]} [label={lab}, fillcolor="{fill}", color="{border}"];')
    for p in pieces:
        for dep in p["depends_on"]:
            lines.append(f'  {dep} -> {p["id"]};')
    lines.append("}")
    svg = subprocess.run(["dot", "-Tsvg"], input="\n".join(lines), text=True, check=True,
                         capture_output=True).stdout
    return svg


def make_index(pieces, count):
    lines = [
        "# Lean blueprint", "",
        f"**Work in progress. {count} proof pieces are kernel-checked.**", "",
        "This tracks the conditional first milestone for the public prime-field factoring algorithm.",
        "Named hypotheses are shown in blue and excluded from the count. A checked piece is not a",
        "claim that its dependents or the whole algorithm have been verified. This is a count of",
        "defined proof pieces, not a percentage of the labor or a projection of completion time.", "",
        "![Dependency graph. Arrows run from prerequisites to dependents.](blueprint.svg)", "",
        "## Dependency and status index", "",
        "| ID | Piece | Status | Depends on | Scope |",
        "| --- | --- | --- | --- | --- |",
    ]
    for p in pieces:
        title = p["title"]
        if p.get("source") and p.get("evidence"):
            source_url = (f'https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/'
                          f'{p["evidence"]}/Lean/{p["source"]}')
            title = f'[{title}]({source_url})'
        status = STYLES[p["status"]][0]
        if p.get("evidence"):
            status = f'{status} ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/{p["evidence"]}))'
        deps = ", ".join(p["depends_on"]) or "None"
        lines.append(f'| {p["id"]} | {title} | {status} | {deps} | {p["scope"]} |')
    lines.extend(["", "Update [the status manifest](blueprint.json) when a scoped theorem passes the",
                  "pinned build and axiom audit. Keep the piece IDs stable and explain any changes",
                  "to the denominator. Run `python3 Lean/render-blueprint.py` from the repository",
                  "root with Graphviz installed, then commit the regenerated SVG and index.", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Fail if generated files are stale")
    args = parser.parse_args()
    pieces = read_manifest()
    checked = sum(p["status"] == "checked" for p in pieces)
    total = sum(p["status"] != "assumption" for p in pieces)
    count = f"{checked}/{total}"
    outputs = {"blueprint.svg": make_graph(pieces, count),
               "BLUEPRINT.md": make_index(pieces, count)}
    for name, rendered in outputs.items():
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_text() != rendered:
                raise SystemExit(f"Generated file out of date: {name}")
        else:
            path.write_text(rendered)


if __name__ == "__main__":
    main()
