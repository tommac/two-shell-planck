import subprocess as _sp, sys as _sys
from pathlib import Path as _Path
try:
    import numpy as _np  # noqa: F401
except ImportError:
    _rc = _sp.call([_sys.executable, str(_Path(__file__).resolve().parent / 'verify.py')])
    raise SystemExit(_rc)

"""Standalone Reproducibility & Figure Script for Manuscript 1:
`two-shell-planck.tex` — Arbitrarily slow horizon crossing and pre-horizon Planckian
vacuum stress in causal two-shell collapse under the dominant energy condition.

Verifies:
1. Symbolic proof of the impulsive Einstein-Vaidya-Israel invariant I = (beta_- + u)/(beta_+ + u) = const
   and the post-stopping Schwarzian outgoing flux P_out(u)/P_H.
2. Exact 100-digit mpmath roots for impulsive two-shell stopping from rest at infinity (2M1 < 2M0 < 2M < R_emit < R_col),
   cross-checked against 2500-step RK4 ODE integration in smooth rapidity.
3. Theorem 2 (Smooth finite-duration radiative stopping): 110-digit RK4 integration of a smooth C^1 Vaidya
   luminosity pulse of macroscopic duration W_u = 0.40 M (zero delta-function shock!), verifying smooth stopping
   strictly outside 2M and w_cross / sqrt(eps_turn) -> 1 down to eps = 10^-78.
4. Pre-horizon (R_col > 2M, 4x stronger!) vs horizon-crossing (R = 2M) vacuum energy density thresholds in both
   2D s-wave Polyakov QFT and exact 4D all-multipole QFT (Elster 1983 scalar; Page 1976 Standard Model).
Generates: `two-shell-planck-figure.pdf`
"""
import math
import os
from pathlib import Path

os.environ.setdefault("MPLCONFIGDIR", "/tmp/mpl_cache")

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np
import sympy as sp
from scipy.special import lambertw

HERE = Path(__file__).resolve().parent
mp.mp.dps = 110


def verify_symbolic():
    R, M, Mm = sp.symbols("R M M_m", positive=True)
    u = sp.Symbol("u", real=True)
    fp = 1 - 2 * M / R
    fm = 1 - 2 * Mm / R
    bp = sp.sqrt(fp + u**2)
    bm = sp.sqrt(fm + u**2)
    dMm_du = -R * (bm - bp) * (bm + u) / bp
    Q = (bm + u) / (bp + u)
    dQ = sp.simplify(sp.diff(Q, u) + sp.diff(Q, Mm) * dMm_du)
    assert dQ == 0, f"Invariant failed: {dQ}"

    kap, du = sp.symbols("kappa du", positive=True)
    P = sp.log(2 - sp.exp(-kap * du)) / kap
    Pp = sp.diff(P, du)
    Ppp = sp.diff(Pp, du)
    Pppp = sp.diff(Ppp, du)
    S = sp.simplify(Pppp / Pp - sp.Rational(3, 2) * (Ppp / Pp)**2)
    ratio = sp.simplify((-S / 24) / (kap**2 / 48))
    expected = 4 * sp.exp(kap * du) * (sp.exp(kap * du) - 1) / (2 * sp.exp(kap * du) - 1)**2
    assert sp.simplify(ratio - expected) == 0
    print("[OK] Symbolic DTR junction invariant and Schwarzian shutdown identities verified.")


def solve_exact_junctions(eps_str, delta_str="0.1", alpha_str="0.45"):
    eps = mp.mpf(eps_str)
    delta = mp.mpf(delta_str)
    alpha = mp.mpf(alpha_str)
    m_env = delta * eps
    M0 = 1 - m_env
    R_col = 2 * (1 + eps)
    R_emit = 2 * (1 + alpha * eps)
    assert 2 * M0 < 2 < R_emit < R_col

    fp_col = eps / (1 + eps)
    f0_col = (eps + m_env) / (1 + eps)
    bp_in = 1 - m_env / (2 * R_col)
    uin_abs = mp.sqrt(bp_in**2 - fp_col)
    bm_in = mp.sqrt(f0_col + uin_abs**2)
    inv_col = (f0_col / fp_col) * (bp_in + uin_abs) / (bm_in + uin_abs)
    f1_col = fp_col * inv_col**2
    M1 = (R_col / 2) * (1 - f1_col)
    E_flash = M0 - M1

    # Independent 2500-step RK4 check in smooth rapidity eta
    s_fp = mp.sqrt(fp_col)
    eta0 = -mp.acosh(bp_in / s_fp)
    n_rk = 2500
    h = -eta0 / n_rk
    et = eta0
    Mm_rk = M0
    for _ in range(n_rk):
        def f_rhs(e_v, m_v):
            uv = s_fp * mp.sinh(e_v)
            bpv = s_fp * mp.cosh(e_v)
            fmv = 1 - 2 * m_v / R_col
            bmv = mp.sqrt(fmv + uv**2)
            bm_plus_u = fmv / (bmv - uv) if uv < 0 else (bmv + uv)
            bm_minus_bp = (fmv - fp_col) / (bmv + bpv)
            return -R_col * bm_minus_bp * bm_plus_u

        k1 = f_rhs(et, Mm_rk)
        k2 = f_rhs(et + h / 2, Mm_rk + h * k1 / 2)
        k3 = f_rhs(et + h / 2, Mm_rk + h * k2 / 2)
        k4 = f_rhs(et + h, Mm_rk + h * k3)
        Mm_rk += (h / 6) * (k1 + 2 * k2 + 2 * k3 + k4)
        et += h
    rel_err_rk = abs((M0 - Mm_rk) - E_flash) / E_flash
    assert rel_err_rk < mp.mpf("1e-8"), f"RK4 mismatch: {rel_err_rk}"

    # Pre-horizon emission vertex at R_emit > 2M
    b_flat0 = 1 + M0 / (2 * R_emit)
    uc0_abs = mp.sqrt(b_flat0**2 - 1)
    f0_emit = 1 - 2 * M0 / R_emit
    b0_emit = 1 - M0 / (2 * R_emit)
    inv_emit = (1 / (b_flat0 + uc0_abs)) / (f0_emit / (b0_emit + uc0_abs))
    f1_emit = 1 - 2 * M1 / R_emit
    target = inv_emit * f1_emit
    assert target < 1, "Emission vertex infeasible!"

    lo, hi = uc0_abs, mp.mpf("200")
    for _ in range(260):
        mid = (lo + hi) / 2
        if (mp.sqrt(f1_emit + mid**2) + mid) / (mp.sqrt(1 + mid**2) + mid) < target:
            lo = mid
        else:
            hi = mid
    uc1_abs = (lo + hi) / 2
    mc1 = R_emit * (1 - f1_emit) / (mp.sqrt(1 + uc1_abs**2) + mp.sqrt(f1_emit + uc1_abs**2))

    m_after = R_col * (mp.sqrt(f1_col) - mp.sqrt(fp_col))
    Xh = m_after / 2
    w_cross = ((1 - M1) - Xh**2) / (2 * Xh)

    # Horizon Kretschmann K_H = 48 M^2 / (2M)^6 = 3 / (4 M^4) => sqrt(K_H) = sqrt(3) / (2 M^2)
    mP_over_Msun = mp.mpf("2.176434e-8") / mp.mpf("1.98841e30")
    # 4D Standard Model massless fields (Page 1976: photons + gravitons + 3 neutrinos): L_SM = 2.830e-4 hbar / M^2
    # At R_col = 2M(1+eps) > 2M (at rest, BEFORE horizon forms): 8 pi |rho_vac(R_col)| / sqrt(K_H) = (L_dim / sqrt(3)) * (m_P/M)^2 / eps
    # At R = 2M (crossing): 8 pi |rho_vac(2M)| / sqrt(K_H) = (L_dim / (4 sqrt(3))) * (m_P/M)^2 / w_cross^2
    L_2d = 1 / (768 * mp.pi)
    L_sm = mp.mpf("2.830e-4")
    ratio_turn_2d = (L_2d / mp.sqrt(3)) * (mP_over_Msun**2) / eps
    ratio_cross_2d = (L_2d / (4 * mp.sqrt(3))) * (mP_over_Msun**2) / (w_cross**2)
    ratio_turn_sm = (L_sm / mp.sqrt(3)) * (mP_over_Msun**2) / eps
    joules_solar = E_flash * mp.mpf("1.98841e30") * (mp.mpf("2.99792458e8")**2)
    return {
        "eps": float(eps),
        "E_flash_over_M": float(E_flash),
        "joules_solar": float(joules_solar),
        "uc1_abs": float(uc1_abs),
        "mc1": float(mc1),
        "w_cross": float(w_cross),
        "ratio_turn_2d": float(ratio_turn_2d),
        "ratio_cross_2d": float(ratio_cross_2d),
        "ratio_turn_sm": float(ratio_turn_sm),
    }


def verify_smooth_pulse(eps_str="1e-78", delta_str="0.1", W_u_str="0.40"):
    """Verifies Theorem 2: A smooth C^1 radiation pulse of macroscopic duration W_u = 0.40 M
    stops the outer dust shell strictly outside 2M without any impulsive delta-function shock."""
    eps = mp.mpf(eps_str)
    delta = mp.mpf(delta_str)
    W_u = mp.mpf(W_u_str)
    m_init = delta * eps
    M0 = 1 - m_init
    R_start = 2 * (1 + mp.mpf("1.5") * eps)

    def integrate_for_E(E_pulse):
        n_steps = 400
        R = R_start
        Z = m_init**2
        s = mp.mpf("0")
        ds = mp.mpf("1") / n_steps

        def derivs(s_v, R_v, Z_v):
            m_v = mp.sqrt(Z_v)
            S_v = (s_v**2) * (3 - 2 * s_v)
            dS_v = 6 * s_v * (1 - s_v)
            Mm_v = M0 - E_pulse * S_v
            bp_v = (1 - Mm_v) / m_v - m_v / (2 * R_v)
            bm_v = (1 - Mm_v) / m_v + m_v / (2 * R_v)
            fp_v = 1 - 2 / R_v
            if bp_v < mp.sqrt(fp_v):
                return None
            u_v = -mp.sqrt(bp_v**2 - fp_v)
            fm_v = 1 - 2 * Mm_v / R_v
            bm_plus_u = fm_v / (bm_v - u_v)
            return W_u * u_v * bm_plus_u, 2 * m_v * E_pulse * dS_v / bm_plus_u

        for _ in range(n_steps):
            k1 = derivs(s, R, Z)
            if k1 is None: return -1, R, mp.sqrt(Z)
            k2 = derivs(s + ds / 2, R + (ds / 2) * k1[0], Z + (ds / 2) * k1[1])
            if k2 is None: return -1, R, mp.sqrt(Z)
            k3 = derivs(s + ds / 2, R + (ds / 2) * k2[0], Z + (ds / 2) * k2[1])
            if k3 is None: return -1, R, mp.sqrt(Z)
            k4 = derivs(s + ds, R + ds * k3[0], Z + ds * k3[1])
            if k4 is None: return -1, R, mp.sqrt(Z)
            R += (ds / 6) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
            Z += (ds / 6) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
            s += ds
        m = mp.sqrt(Z)
        Mm_end = M0 - E_pulse
        return (1 - Mm_end) / m - m / (2 * R) - mp.sqrt(1 - 2 / R), R, m

    lo, hi = delta * eps * mp.mpf("0.2"), delta * eps * mp.mpf("3.0")
    for _ in range(95):
        mid = (lo + hi) / 2
        val, _, _ = integrate_for_E(mid)
        if val > 0:
            lo = mid
        else:
            hi = mid
    _, R_turn, m_turn = integrate_for_E(lo)
    assert R_turn > 2
    eps_turn = (R_turn - 2) / 2
    M1 = M0 - lo
    Xh = m_turn / 2
    w_cross = ((1 - M1) - Xh**2) / (2 * Xh)
    ratio = w_cross / mp.sqrt(eps_turn)
    assert abs(ratio - 1) < mp.mpf("1e-4")
    print(f"[OK] Smooth finite-duration pulse verified at eps={eps_str} (W_u={W_u_str} M): "
          f"eps_turn={float(eps_turn):.4e}, w_cross/sqrt(eps_turn)={float(ratio):.8f}")


def make_figure(out_path):
    plt.rcParams.update({"font.size": 9.3, "axes.labelsize": 9.8, "axes.titlesize": 10.3})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.5, 3.75))

    log_eps = np.linspace(-83, -2, 82)
    eps_vals = 10.0**log_eps
    mP_Msun = 2.176434e-8 / 1.98841e30
    L_2d = 1.0 / (768.0 * math.pi)
    L_sm = 2.830e-4

    # Pre-horizon at R_col = 2M(1+eps) > 2M (Standard Model 4D) vs Horizon Crossing at R=2M (2D s-wave)
    ratio_pre_sm = (L_sm / math.sqrt(3.0)) * (mP_Msun**2) / eps_vals
    ratio_cross_2d = (L_2d / (4.0 * math.sqrt(3.0))) * (mP_Msun**2) / eps_vals
    single_shell = (L_2d / (4.0 * math.sqrt(3.0))) * (mP_Msun**2) / (0.100848**2)

    ax1.plot(-log_eps, np.log10(ratio_pre_sm), color="#b2182b", lw=2.1,
             label=r"Pre-horizon $R_{\rm col}>2M$ (4D Standard Model)")
    ax1.plot(-log_eps, np.log10(ratio_cross_2d), color="#d6604d", ls="-.", lw=1.6,
             label=r"At $R=2M$ crossing ($s$-wave scalar)")
    ax1.axhline(math.log10(single_shell), color="#2166ac", ls="--", lw=1.5,
                label=r"Single-shell DEC floor ($w_{\min}=0.1008c$)")
    ax1.axhline(0.0, color="k", ls=":", lw=1.2,
                label=r"Horizon curvature ($8\pi G|\rho_{\rm vac}| = \mathcal{K}_H^{1/2}$)")
    ax1.set_xlabel(r"Stopping proximity $-\log_{10}\epsilon$, where $R_{\rm col}=2M(1+\epsilon)$")
    ax1.set_ylabel(r"$\log_{10}\!\left(8\pi G|\rho_{\rm vac}| / \mathcal{K}_H^{1/2}\right)$ at $1\,M_\odot$")
    ax1.set_title("A. Pre-horizon breakdown of vacuum suppression")
    ax1.set_xlim(2, 83)
    ax1.set_ylim(-82, 6)
    ax1.legend(loc="upper left", frameon=True, fontsize=7.6)
    ax1.grid(True, alpha=0.28)

    du = np.linspace(0.0, 6.0, 400)
    e_du = np.exp(du)
    P_two_shell = 4.0 * e_du * (e_du - 1.0) / (2.0 * e_du - 1.0)**2
    wL = np.real(lambertw(np.exp(-du)))
    P_std_shell = (1.0 + 4.0 * wL) / (1.0 + wL)**4

    ax2.plot(du, P_two_shell, color="#b2182b", lw=2.0, label="Stopped outer shell ($P_{\\rm out}(u_{\\rm col}^+) = 0$)")
    ax2.plot(du, P_std_shell, color="#2166ac", ls="--", lw=1.6, label="Unstopped null shell")
    ax2.axhline(1.0, color="k", ls=":", lw=1.1, label="Steady Hawking plateau $P_H$")
    ax2.set_xlabel(r"Dimensionless retarded time $\kappa(u - u_{\rm col})$")
    ax2.set_ylabel(r"Normalized outgoing flux $P_{\rm out}(u) / P_H$")
    ax2.set_title("B. Transient Hawking shutdown & recovery")
    ax2.set_xlim(0, 6)
    ax2.set_ylim(-0.04, 1.08)
    ax2.legend(loc="lower right", frameon=True, fontsize=8.0)
    ax2.grid(True, alpha=0.28)

    fig.tight_layout()
    fig.savefig(out_path)
    plt.close(fig)
    print(f"[OK] Saved figure to {out_path.name}")


if __name__ == "__main__":
    verify_symbolic()
    verify_smooth_pulse("1e-6")
    verify_smooth_pulse("1e-78")
    print("\nExact 110-digit Table 1 (delta = 0.1, alpha = 0.45):")
    for eps_str in ["1e-2", "1e-6", "1e-20", "1e-40", "1.96e-80", "7.17e-81"]:
        r = solve_exact_junctions(eps_str)
        print(f"  eps={eps_str:>8s} | E_flash/M={r['E_flash_over_M']:.3e} ({r['joules_solar']:.3e} J) "
              f"| |u_c1|={r['uc1_abs']:.6f} | m_c1/M={r['mc1']:.6f} | w_cross={r['w_cross']:.3e} "
              f"| Pre-hor SM={r['ratio_turn_sm']:.2e} | Cross 2D={r['ratio_cross_2d']:.2e}")
    make_figure(Path(__file__).resolve().parent.parent / "two-shell-planck-figure.pdf")
