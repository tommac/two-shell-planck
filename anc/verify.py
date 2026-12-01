#!/usr/bin/env python3
"""Pure Python standard-library exact arithmetic check for two-shell-planck (110-digit Decimal)."""
from decimal import Decimal, getcontext
import math

getcontext().prec = 115

delta = Decimal("0.1")
alpha = Decimal("0.45")
g0 = alpha + delta
g1 = alpha + 2 * delta + delta * delta
assert 3 * g1 < 4 * g0, "Emission threshold violated"

for exp_p in [2, 6, 20, 40, 80]:
    eps = Decimal(10) ** (-exp_p)
    R_col = 2 * (1 + eps)
    M0 = 1 - delta * eps
    m_env = delta * eps
    f_plus = 1 - Decimal(2) / R_col
    f0 = 1 - 2 * M0 / R_col
    # Infall of outer shell from rest at infinity: beta_- - beta_+ = m_env / R_col with beta_+ = 1 - ...
    # Exact energy from rest at infinity: M - M0 = m_env => beta_- + beta_+ = 2 * (1 - M0) / (m_env / R_col)?
    # From beta_-^2 - beta_+^2 = f0 - f_plus = 2*(1 - M0)/R_col = 2*m_env/R_col:
    # Since beta_- - beta_+ = m_env / R_col, beta_- + beta_+ = 2, so beta_+ = 1 - m_env/(2*R_col), beta_- = 1 + m_env/(2*R_col)!
    beta_p_in = 1 - m_env / (2 * R_col)
    beta_m_in = 1 + m_env / (2 * R_col)
    u_in = -(beta_p_in * beta_p_in - f_plus).sqrt()
    # Lemma 1 invariant I = (beta_- + u) / (beta_+ + u) = (f0 / f_plus) * (beta_+ - u) / (beta_- - u)
    inv_in = (f0 / f_plus) * (beta_p_in - u_in) / (beta_m_in - u_in)
    # At u_out = 0: sqrt(f1) / sqrt(f_plus) = inv_in
    f1 = f_plus * inv_in * inv_in
    M1 = R_col * (1 - f1) / 2
    E_flash = M0 - M1
    m_after = R_col * (f1.sqrt() - f_plus.sqrt())
    Xh = m_after / 2
    u_h_abs = ((1 - M1) - Xh * Xh) / (2 * Xh)
    w_cross = u_h_abs / (1 + u_h_abs * u_h_abs).sqrt()
    rel_err = abs(w_cross / eps.sqrt() - 1)
    assert E_flash > 0 and M1 < M0 and rel_err < Decimal("2") * eps, f"Failed at 1e-{exp_p}"

print("[OK] two-shell-planck stdlib 115-digit Decimal verification passed down to eps = 1e-80.")
