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
    eval_rat_pair,
    verify_all_n_cert,
    verify_concrete_brute_force,
    verify_farkas_m5_n5,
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


@pytest.mark.parametrize("key", ["m4_n4_upper", "m4_n4_lower", "m5_n5_upper", "m5_n6_lower"])
def test_fixed_n_concrete_brute_force(key):
    c = CERTS[key]
    res = verify_concrete_brute_force(
        key, c["blocks"], c["n"], c["m"], c["sgn"],
        Fraction(c["lam"][0], c["lam"][1]), c["is_upper"], is_poly=False,
    )
    assert res["W"] == 1 + c["n"] + c["n"] ** 2


@pytest.mark.parametrize("key", ["m4_n5p_upper", "m4_n5p_lower", "m5_n6p_upper", "m5_n7p_lower"])
def test_infinite_family_instantiation_brute_force(key):
    c = CERTS[key]
    n0 = c["n0"]
    lam_q = eval_rat_pair(c["lam"], n0)
    res = verify_concrete_brute_force(
        f"{key}@{n0}", c["blocks"], n0, c["m"], c["sgn"], lam_q, c["is_upper"], is_poly=True,
    )
    assert res["W"] == 1 + n0 + n0 ** 2


def test_farkas_dual_refutation_m5_n5():
    res = verify_farkas_m5_n5()
    assert res["bound"] == "7444/6193"
    assert res["matrices_verified"] == 6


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
