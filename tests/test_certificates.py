"""Pytest suite for zero-float Recht-Re m=4 and m=5 exact certificates + red-team negative controls."""
from __future__ import annotations

import copy
import os
import sys
from fractions import Fraction

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "src"))
from certs_data import CERTS
from verify_zero_float import (
    audit_zero_float_ast,
    bareiss_leading_minors_Z,
    eval_rat_pair,
    exact_ldlt_Q,
    verify_all_n_cert,
    verify_concrete_brute_force,
    verify_farkas_m5_n5,
    verify_gns_m5_n5_matrix_counterexample,
    verify_rank1_witness_m4,
)


def test_zero_float_ast_gate():
    src_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "src")
    res = audit_zero_float_ast([
        os.path.join(src_dir, "verify_zero_float.py"),
        os.path.join(src_dir, "certs_data.py"),
    ])
    assert res == (0, 0, 0)


@pytest.mark.parametrize("key", ["m4_n5p_upper", "m4_n5p_lower", "m5_n6p_upper", "m5_n7p_lower"])
def test_infinite_family_symbolic_Qn(key):
    res = verify_all_n_cert(key, CERTS[key])
    assert res["orbits_verified"] == 76
    assert res["minors_verified"] in (25, 26)
    assert res["symbolic_Z_verified"] is True


@pytest.mark.parametrize("key", ["m4_n4_upper", "m4_n4_lower", "m5_n5_upper", "m5_n6_lower"])
def test_fixed_n_concrete_brute_force(key):
    c = CERTS[key]
    res = verify_concrete_brute_force(
        key, c["blocks"], c["n"], c["m"], c["sgn"],
        Fraction(c["lam"][0], c["lam"][1]), c["is_upper"], is_poly=False,
    )
    assert res["W"] == 1 + c["n"] + c["n"] ** 2


@pytest.mark.parametrize("key", ["m4_n5p_upper", "m4_n5p_lower", "m5_n6p_upper", "m5_n7p_lower"])
@pytest.mark.parametrize("offset", [0, 1])
def test_infinite_family_instantiation_brute_force(key, offset):
    c = CERTS[key]
    nv = c["n0"] + offset
    lam_q = eval_rat_pair(c["lam"], nv)
    res = verify_concrete_brute_force(
        f"{key}@{nv}", c["blocks"], nv, c["m"], c["sgn"], lam_q, c["is_upper"], is_poly=True,
    )
    assert res["W"] == 1 + nv + nv ** 2


def test_farkas_dual_refutation_m5_n5():
    res = verify_farkas_m5_n5()
    assert res["bound"] == "7444/6193"
    assert res["matrices_verified"] == 6


def test_gns_31x31_matrix_counterexample_m5_n5():
    res = verify_gns_m5_n5_matrix_counterexample()
    assert res["dim"] == 31
    assert res["permutations_checked"] == 120
    assert res["rayleigh"] == "-7444/6193"


def test_rank1_lower_witness_m4():
    res = verify_rank1_witness_m4((4, 5, 6, 8))
    assert res["rayleigh"] == "-27/256"


def test_red_team_corrupted_bound_rejected():
    """Adversarial control: tightening lam1 below 1 must fail word-identity verification."""
    c = CERTS["m4_n4_upper"]
    with pytest.raises(AssertionError):
        verify_concrete_brute_force(
            "bad_lam", c["blocks"], c["n"], c["m"], c["sgn"],
            Fraction(99, 100), c["is_upper"], is_poly=False,
        )


def test_red_team_corrupted_pivot_rejected():
    """Adversarial control: negating a diagonal Gram block entry must fail Bareiss minor check."""
    c_bad = copy.deepcopy(CERTS["m4_n5p_upper"])
    num, den = c_bad["blocks"]["Bsym"][0][0]
    c_bad["blocks"]["Bsym"][0][0] = (tuple(-x for x in num), den)
    with pytest.raises(AssertionError):
        verify_all_n_cert("bad_pivot", c_bad)


def test_red_team_n0_shift_too_low_rejected():
    """Adversarial control: m=4 n>=5 certificate does not falsely pass n0=4 positivity."""
    c_bad = copy.deepcopy(CERTS["m4_n5p_upper"])
    c_bad["n0"] = 4
    with pytest.raises(AssertionError):
        verify_all_n_cert("bad_n0", c_bad)


def test_red_team_perturbed_farkas_moment_rejected():
    """Adversarial control: perturbing a Farkas dual moment must fail 31x31 LDL^T positivity."""
    fc_bad = copy.deepcopy(CERTS["m5_n5_farkas"])
    # Perturb the second-moment orbit (0, 0) by -1/2
    idx_00 = fc_bad["rep_orbs"].index((0, 0))
    p, q = fc_bad["y"][idx_00]
    fc_bad["y"][idx_00] = (2 * p - q, 2 * q)
    with pytest.raises(AssertionError):
        verify_farkas_m5_n5(fc_bad)


def test_red_team_asymmetric_matrix_rejected():
    """Adversarial control: asymmetric matrices must be rejected before LDL^T and Bareiss."""
    with pytest.raises(AssertionError):
        exact_ldlt_Q([[Fraction(2), Fraction(1)], [Fraction(0), Fraction(2)]])
    with pytest.raises(AssertionError):
        bareiss_leading_minors_Z([[(2,), (1,)], [(0,), (2,)]])
