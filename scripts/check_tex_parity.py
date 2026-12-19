"""Strict parity checker between paper/main.tex, verification_summary.json, and Lean."""

import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    tex_path = os.path.join(ROOT, "paper", "main.tex")
    lean_path = os.path.join(ROOT, "lean", "CentralizerRank", "Basic.lean")
    audit_path = os.path.join(ROOT, "lean", "AuditAxioms.lean")
    sum_path = os.path.join(ROOT, "data", "verification_summary.json")

    with open(tex_path, encoding="utf-8") as f:
        tex = f.read()
    with open(lean_path, encoding="utf-8") as f:
        lean = f.read()
    with open(audit_path, encoding="utf-8") as f:
        audit = f.read()
    with open(sum_path, encoding="utf-8") as f:
        summary = json.load(f)

    # 1. Single documentclass and LF check
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"
    assert "\r" not in tex, "paper/main.tex must use LF line endings"
    assert "\r" not in lean, "Basic.lean must use LF line endings"

    # 2. No em-dash / en-dash / double-hyphen prose artifacts (ignore LaTeX comments? check non-comment prose)
    for ch_name, ch in [("em-dash", "\u2014"), ("en-dash", "\u2013")]:
        assert ch not in tex, f"Forbidden {ch_name} found in paper/main.tex"

    # Check author spelling (no tilde in Lluis Eriksson)
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'\i s" not in tex, (
        "Author must be plain ASCII 'Lluis Eriksson'"
    )
    assert "Lluis Eriksson" in tex

    # 3. No hardcoded 40-char commit SHAs in paper/main.tex
    hex40 = re.findall(r"\b[0-9a-f]{40}\b", tex)
    assert not hex40, f"Hardcoded 40-char SHA found in paper/main.tex: {hex40}"

    # 4. No forbidden overclaim wording
    forbidden = [
        "axiom-free",
        "completely self-contained analytical proof",
        "zero axioms",
    ]
    lower_tex = tex.lower()
    for phrase in forbidden:
        assert phrase not in lower_tex, f"Forbidden phrase '{phrase}' in paper/main.tex"

    # 5. Extract audited Lean theorem names from AuditAxioms.lean and verify exact presence in Basic.lean
    audited = re.findall(r"#print axioms CentralizerRank\.([A-Za-z0-9_]+)", audit)
    assert len(audited) >= 55, f"Expected >= 55 audited theorems, found {len(audited)}"
    lean_defs = set(re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_]+)\b", lean, re.M))
    missing = [name for name in audited if name not in lean_defs]
    assert not missing, f"Audited names missing from Basic.lean: {missing}"
    # Every non-private theorem in Basic.lean should be audited
    unaudited = sorted(lean_defs - set(audited))
    assert not unaudited, f"Public theorems missing from AuditAxioms.lean: {unaudited}"

    # Verify Lean count mentioned in TeX matches len(audited)
    count_str = str(len(audited))
    assert (
        f"${count_str}$ audited" in tex
        or f"{count_str} audited" in tex
        or f"${count_str}$ Lean" in tex
        or f"{count_str} Lean" in tex
        or f"{count_str} public" in tex
    ), f"Expected paper/main.tex to state exact audited theorem count {count_str}"

    # 6. Verify every row of the benchmark table in paper/main.tex against verification_summary.json
    rec_map = {tuple(r["partition"]): r for r in summary["layer_records"]}
    # Rows look like: `(4, 2, 1) & 6 & 238 & 1533 & 2 & 4 & 3 & 9 \\`
    row_re = re.compile(
        r"\$\(([0-9, ]+)\)\$\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*\\\\"
    )
    rows = row_re.findall(tex)
    assert len(rows) >= 16, f"Expected >= 16 benchmark table rows parsed from TeX, got {len(rows)}"
    for ps_str, uc, sc, tc, ru, rs, rt, rtot in rows:
        ps = tuple(int(x.strip()) for x in ps_str.split(",") if x.strip())
        assert ps in rec_map, f"Table row {ps} not in verification_summary.json"
        r = rec_map[ps]
        assert int(uc) == r["U_card"], f"{ps} U_card mismatch"
        assert int(sc) == r["Sigma_card"], f"{ps} Sigma_card mismatch"
        assert int(tc) == r["T_card"], f"{ps} T_card mismatch"
        assert int(ru) == r["r_U"], f"{ps} r_U mismatch"
        assert int(rs) == r["r_Sigma_U"], f"{ps} r_Sigma_U mismatch"
        assert int(rt) == r["r_T_Sigma"], f"{ps} r_T_Sigma mismatch"
        assert int(rtot) == r["r_total"], f"{ps} r_total mismatch"

    print(
        f"PARITY CHECK PASSED: {len(audited)} audited Lean theorems, "
        f"{len(rows)} TeX benchmark rows verified exactly."
    )


if __name__ == "__main__":
    main()
