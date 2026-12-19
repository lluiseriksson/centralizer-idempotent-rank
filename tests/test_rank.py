"""Pytest suite (run with -W error) for the exact rank of T(X, P, S) and C(e)."""

import ast
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_purity():
    path = os.path.join(ROOT, "scripts", "verify_zero_float.py")
    with open(path, encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src)
    float_consts = 0
    float_calls = 0
    forbidden_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("math", "numpy", "scipy", "cmath", "decimal"):
                    forbidden_imports += 1
        if isinstance(node, ast.ImportFrom):
            if node.module in ("math", "numpy", "scipy", "cmath", "decimal"):
                forbidden_imports += 1
    assert (float_consts, float_calls, forbidden_imports) == (0, 0, 0)
    # Also ensure zero true-division (/) operators anywhere in verify_zero_float.py
    true_divs = sum(1 for node in ast.walk(tree) if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div))
    assert true_divs == 0


def test_centralizer_bijection_all_n_le_5():
    for n in range(1, 6):
        for ps in vzf.all_partitions(n):
            vzf.verify_centralizer_bijection(ps)


def test_problem1_uniform_regular():
    assert vzf.profile_invariants((2,))["r_total"] == 2
    assert vzf.profile_invariants((2, 2))["r_total"] == 3
    for m in range(3, 25):
        assert vzf.profile_invariants((2,) * m)["r_total"] == 4


def test_problem2_all_uniform():
    assert vzf.profile_invariants((1,))["r_total"] == 1
    assert vzf.profile_invariants((1, 1))["r_total"] == 2
    for m in range(3, 20):
        assert vzf.profile_invariants((1,) * m)["r_total"] == 3
    assert vzf.profile_invariants((3,))["r_total"] == 3
    for k in range(4, 20):
        assert vzf.profile_invariants((k,))["r_total"] == 4
    for m in range(2, 12):
        for k in range(3, 12):
            inv = vzf.profile_invariants((k,) * m)
            assert (inv["r_U"], inv["r_Sigma_U"], inv["r_T_Sigma"], inv["r_total"]) == (2, 2, 1, 5)


def test_problem3_all_regular():
    # Type (a): u >= 1 size-2 blocks and t >= 1 singletons
    assert vzf.profile_invariants((2, 1))["r_total"] == 3
    assert vzf.profile_invariants((2, 2, 1))["r_total"] == 4
    assert vzf.profile_invariants((2, 1, 1))["r_total"] == 4
    for u in range(3, 10):
        assert vzf.profile_invariants((2,) * u + (1,))["r_total"] == 5
    for t in range(3, 10):
        assert vzf.profile_invariants((2,) + (1,) * t)["r_total"] == 5
    for u in range(2, 8):
        for t in range(2, 8):
            assert vzf.profile_invariants((2,) * u + (1,) * t)["r_total"] == 6
    # Type (b): one block of size k >= 3 and t >= 1 singletons
    assert vzf.profile_invariants((3, 1))["r_total"] == 5
    for k in range(4, 15):
        assert vzf.profile_invariants((k, 1))["r_total"] == 6
    for k in range(3, 12):
        for t in range(2, 10):
            assert vzf.profile_invariants((k,) + (1,) * t)["r_total"] == 7


def test_boundary_and_gap_cases():
    # Exact layer tuples for tricky non-uniform and multi-run profiles
    cases = {
        (3, 2): (1, 3, 1, 5),
        (3, 2, 1): (1, 3, 3, 7),
        (4, 2): (2, 4, 1, 7),
        (4, 3): (2, 4, 1, 7),
        (4, 2, 1): (2, 4, 3, 9),
        (4, 3, 1): (2, 5, 3, 10),
        (4, 3, 2): (2, 5, 3, 10),
        (4, 3, 2, 1): (2, 5, 6, 13),
        (3, 3, 2): (2, 3, 2, 7),
        (3, 3, 2, 2): (3, 3, 3, 9),
        (3, 2, 2, 1, 1): (3, 3, 5, 11),
        (4, 4, 3, 2, 2, 1, 1): (5, 5, 9, 19),
    }
    for ps, expected in cases.items():
        inv = vzf.profile_invariants(ps)
        assert (inv["r_U"], inv["r_Sigma_U"], inv["r_T_Sigma"], inv["r_total"]) == expected, ps


def test_full_closures_match_summary():
    sum_path = os.path.join(ROOT, "data", "verification_summary.json")
    with open(sum_path, encoding="utf-8") as f:
        summary = json.load(f)
    assert summary["centralizer_bijection_partitions_n_le_5"] == 18
    assert summary["counting_identity_partitions_n_le_20"] == 2713
    assert summary["wr_a_checks"] == 7
    assert summary["wr_pair_checks"] == 56
    assert len(summary["layer_records"]) == 32
    for rec in summary["layer_records"]:
        assert rec["U_closed"] and rec["Sigma_closed"] and rec["T_closed"]
        assert rec["r_total"] == rec["r_U"] + rec["r_Sigma_U"] + rec["r_T_Sigma"]


def test_full_closure_non_uniform_samples():
    for ps in [(2, 1), (3, 2), (3, 2, 1), (4, 2), (4, 2, 1), (3, 3, 2), (2, 2, 1, 1)]:
        _, sig_card, t_card = vzf.exact_cardinalities(ps)
        ug = vzf.build_unit_generators(ps)
        sg = vzf.build_sigma_rel_generators(ps)
        tg = vzf.build_collapse_rel_generators(ps)
        inv = vzf.profile_invariants(ps)
        assert len(ug) == inv["r_U"]
        assert len(sg) == inv["r_Sigma_U"]
        assert len(tg) == inv["r_T_Sigma"]
        assert vzf.closure_size(ug + sg, sig_card) == sig_card
        assert vzf.closure_size(ug + sg + tg, t_card) == t_card


def test_elementary_merge_both_branches():
    vzf.verify_elementary_merge_identities()


def test_product_sum_cardinality_identity():
    for ps in [(1,), (2, 1), (3, 2, 1), (4, 3, 2), (3, 3, 2, 2), (5, 3, 1)]:
        _, _, t_card = vzf.exact_cardinalities(ps)
        prod_sum = 1
        for ki in ps:
            prod_sum *= sum(kj ** (ki - 1) for kj in ps)
        assert t_card == prod_sum
