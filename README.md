# Arbitrarily slow horizon crossing and pre-horizon Planckian vacuum stress in causal two-shell collapse under the dominant energy condition

**Tom Maciejewski** · Preprint, 2026 · [Read the paper (PDF)](paper.pdf) · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24726664.svg)](https://doi.org/10.5281/zenodo.24726664)

## Abstract

Standard derivations of black-hole formation and Hawking radiation assume that collapsing matter crosses its gravitational radius rapidly enough to keep quantum vacuum stresses negligible compared with classical spacetime curvature. For a single isolated spherical shell obeying the dominant energy condition, that assumption holds: the shell must cross its horizon faster than 10.08% of light speed, keeping quantum stresses roughly 78 orders of magnitude below the horizon curvature at one solar mass. Here we prove that this classical protection fails once a collapsing body has more than one layer and radiates before becoming trapped. Starting two concentric pressureless dust shells from rest at infinity around flat space, an outgoing radiation pulse emitted by the inner core—strictly before any horizon or trapped surface exists anywhere in spacetime—can bring the outer layer to complete rest arbitrarily close to the future horizon, both for an instantaneous flash and for a smooth pulse of macroscopic duration. The outer layer then falls across the horizon arbitrarily slowly. Even for completely transparent four-dimensional Standard Model quantum fields, the resulting vacuum energy density reaches classical horizon curvature strictly outside the horizon before any trapped surface forms, while a reflecting surface experiences an exact transient shutdown of outgoing Hawking emission. Classical energy conditions alone therefore do not guarantee semiclassical horizon formation.

## What was done

- An exact Israel-Vaidya junction conservation law (Lemma 1) across outgoing null radiation for a pressureless (p = 0) dust shell, paired with exact closed-form two-shell solutions starting from rest at infinity around flat space (Theorem 1).
- A smooth finite-duration generalization (Theorem 2) showing that outgoing radiation pulses of macroscopic retarded duration W_u = O(M) bring the outer p = 0 dust shell smoothly to rest at R_turn = 2M(1 + eps_turn) > 2M without delta-function curvature shocks.
- Four-dimensional renormalized quantum vacuum stress evaluation across all angular multipoles (photons, gravitons, and light neutrinos), showing that vacuum energy density peaks at the pre-horizon turning point R_col > 2M at four times its horizon value and reaches classical horizon curvature before any trapped surface forms.
- Exact exterior null ray mapping showing macroscopic advanced-time delay Delta v = 4M ln 2 and transient Hawking shutdown P_out(u_col^+) = 0 on a reflecting boundary.

## Contents

| File | What it is |
|---|---|
| [`paper.pdf`](paper.pdf) | Compiled manuscript |
| [`paper.tex`](paper.tex) | LaTeX source |
| [`paper.bib`](paper.bib) | Structured BibTeX references |
| [`two-shell-planck-figure.pdf`](two-shell-planck-figure.pdf) | Vector PDF figure |
| [`TwoShellPlanck/`](TwoShellPlanck/) | Zero-dependency Lean 4.35.0 formalization (`lake build && lake env leanchecker --fresh`) |
| [`anc/`](anc/) | Verification scripts (`anc/verify.py`, `anc/check_two_shell_planck.py`) and recorded output (`anc/verification-output.txt`) |

## Checking the computations

```bash
python3 anc/verify.py
python3 anc/check_two_shell_planck.py
lake build
lake env lean AxiomAudit.lean
lake env leanchecker --fresh
```

## Citing this paper

```bibtex
@misc{maciejewski2026twoshell,
  author = {Maciejewski, Tom},
  title  = {Arbitrarily slow horizon crossing and pre-horizon Planckian vacuum stress in causal two-shell collapse under the dominant energy condition},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.24726664},
}
```

## Status

This is a preprint and has not been peer reviewed. If you find an error, please open an issue.

## License

The paper is licensed under [CC BY 4.0](LICENSE). The code and formalization files are under the [MIT License](LICENSE-CODE).
