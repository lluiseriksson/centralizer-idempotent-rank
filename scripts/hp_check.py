"""50-digit mpmath high-precision cross-verification of T(X, P, S) cardinalities and ranks."""

import json
import os
import mpmath as mp

mp.mp.dps = 50


def exact_uniform_t_card(m, k):
    """Exact cardinality of T(X, P, S) for m uniform blocks of size k: (m * k^(k-1))^m."""
    return (m * (k ** (k - 1))) ** m


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    with open(os.path.join(root, "data", "verification_summary.json"), encoding="utf-8") as f:
        summary = json.load(f)

    # 1. Cross-verify all uniform records against closed form (m * k^(k-1))^m
    uniform_checks = 0
    for rec in summary["layer_records"]:
        ps = rec["partition"]
        if len(set(ps)) == 1:
            m = len(ps)
            k = ps[0]
            expected_t = exact_uniform_t_card(m, k)
            assert rec["T_card"] == expected_t, f"Mismatch for {ps}: {rec['T_card']} != {expected_t}"
            # Verify |Sigma| = m! * k^(m*(k-1))
            expected_sig = mp.factorial(m) * (k ** (m * (k - 1)))
            assert mp.mpf(rec["Sigma_card"]) == expected_sig
            # Verify |U| = m! * ((k-1)!)^m
            expected_u = mp.factorial(m) * (mp.factorial(k - 1) ** m)
            assert mp.mpf(rec["U_card"]) == expected_u
            uniform_checks += 1

    # 2. High-precision 50-digit ratios |U|/|Sigma| and |Sigma|/|T| for uniform (k^m)
    ratios = []
    for k in (1, 2, 3, 4):
        for m in (1, 2, 3, 5, 10):
            u = mp.factorial(m) * (mp.factorial(k - 1) ** m)
            sig = mp.factorial(m) * (mp.mpf(k) ** (m * (k - 1)))
            tot = (mp.mpf(m) * (mp.mpf(k) ** (k - 1))) ** m
            r_u_sig = u / sig
            r_sig_t = sig / tot
            assert 0 < r_u_sig <= 1
            assert 0 < r_sig_t <= 1
            # Exact algebraic identity check:
            # |U|/|Sigma| = ((k-1)!/k^(k-1))^m, |Sigma|/|T| = m!/m^m
            lhs1 = r_u_sig
            rhs1 = (mp.factorial(k - 1) / (mp.mpf(k) ** (k - 1))) ** m
            lhs2 = r_sig_t
            rhs2 = mp.factorial(m) / (mp.mpf(m) ** m)
            err1 = abs(lhs1 - rhs1)
            err2 = abs(lhs2 - rhs2)
            assert err1 < mp.mpf("1e-45"), f"err1={err1}"
            assert err2 < mp.mpf("1e-45"), f"err2={err2}"
            ratios.append({
                "k": k,
                "m": m,
                "U_over_Sigma_err": mp.nstr(err1, 10),
                "Sigma_over_T_err": mp.nstr(err2, 10),
                "U_over_Sigma_10d": mp.nstr(r_u_sig, 10),
                "Sigma_over_T_10d": mp.nstr(r_sig_t, 10),
            })

    # 3. Cross-verify all non-uniform records satisfy 1 <= |U| <= |Sigma| <= |T|
    for rec in summary["layer_records"]:
        u = mp.mpf(rec["U_card"])
        s = mp.mpf(rec["Sigma_card"])
        t = mp.mpf(rec["T_card"])
        assert 1 <= u <= s <= t
        assert rec["r_total"] == rec["r_U"] + rec["r_Sigma_U"] + rec["r_T_Sigma"]

    # 4. Also verify exact closed form of |T(X, P, S)| = prod_i (sum_j |P_j|^{|P_i|-1})!
    # Check: sum_{alpha in T_m} prod_i |P_{alpha(i)}|^{|P_i|-1} == prod_i sum_j |P_j|^{|P_i|-1}
    for rec in summary["layer_records"]:
        ps = rec["partition"]
        prod_sum = 1
        for ki in ps:
            s_val = 0
            for kj in ps:
                s_val += kj ** (ki - 1)
            prod_sum *= s_val
        assert prod_sum == rec["T_card"], f"Product-sum identity failed for {ps}"

    out = {
        "dps": 50,
        "uniform_checks": uniform_checks,
        "product_sum_records_checked": len(summary["layer_records"]),
        "ratio_checks": len(ratios),
        "sample_ratios": ratios[:8],
    }
    print(json.dumps(out, indent=2))
    print("HP CHECK PASSED (50 dps).")


if __name__ == "__main__":
    main()
