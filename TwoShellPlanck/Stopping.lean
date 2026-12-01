/-
  TwoShellPlanck/Stopping.lean

  Zero-dependency Lean 4.35.0 formalization of Section 3 (Theorem 1 stopping algebra):
  1. `admissible_alpha_window_nonempty`: For any `0 < delta` with `3 * delta < 1`,
     `2 * delta + 3 * delta^2 < 1` via `1 - 2d - 3d^2 = (1 - 3d)(1 + d) > 0`.
  2. `emission_threshold_iff`: With `gamma_0 = alpha + delta` and `gamma_1 = alpha + 2*delta + delta^2`,
     `3 * gamma_1 < 4 * gamma_0 <-> 2 * delta + 3 * delta^2 < alpha`.
  3. `post_emission_core_mass_sq_pos`: `3 * gamma_1 < 4 * gamma_0` with `gamma_0, gamma_1 > 0`
     implies `16 * gamma_0^2 - 9 * gamma_1^2 > 0`.
  4. `pre_horizon_causal_ordering`: Proves `2 M_1 < 2 M_0 < 2 M < R_emit < R_col`, confirming
     no trapped surface or event horizon exists anywhere at or before emission and stopping.
  5. `horizon_crossing_delta_cancellation`: Proves the exact cancellation of envelope fraction
     `delta` in `w_cross`: `(delta * (2 + delta) * eps - (delta * s)^2) = 2 * (delta * s) * s`
     when `s^2 = eps`.
  6. `table1_benchmark_admissible`: Certifies Theorem 1 hypotheses for Table 1's parameters
     `delta = 1/10, alpha = 9/20` (`198 < 220`).
-/

namespace TwoShellPlanck

open Lean.Grind

/-- Non-emptiness of the causal emission window `(2*delta + 3*delta^2, 1)` for all `0 < delta < 1/3`. -/
theorem admissible_alpha_window_nonempty
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (delta : R) (hd0 : 0 < delta) (hd1 : 3 * delta < 1) :
    2 * delta + 3 * delta * delta < 1 := by
  have h1 : 0 < 1 - 3 * delta := by grind
  have h2 : 0 < 1 + delta := by grind
  have hprod : 0 < (1 - 3 * delta) * (1 + delta) := OrderedRing.mul_pos h1 h2
  grind

/-- Exact equivalence between the core emission root condition `3 * gamma_1 < 4 * gamma_0`
    and `2 * delta + 3 * delta^2 < alpha`. -/
theorem emission_threshold_iff
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (delta alpha : R) :
    let gamma_0 := alpha + delta
    let gamma_1 := alpha + 2 * delta + delta * delta
    3 * gamma_1 < 4 * gamma_0 ↔ 2 * delta + 3 * delta * delta < alpha := by
  dsimp
  constructor <;> intro h <;> grind

/-- Positivity of the post-emission inner core rest-mass radicand `16 * gamma_0^2 - 9 * gamma_1^2`. -/
theorem post_emission_core_mass_sq_pos
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (gamma_0 gamma_1 : R)
    (hg0 : 0 < gamma_0) (hg1 : 0 < gamma_1)
    (hthr : 3 * gamma_1 < 4 * gamma_0) :
    0 < 16 * gamma_0 * gamma_0 - 9 * gamma_1 * gamma_1 := by
  have hdiff : 0 < 4 * gamma_0 - 3 * gamma_1 := by grind
  have hsum : 0 < 4 * gamma_0 + 3 * gamma_1 := by grind
  have hprod : 0 < (4 * gamma_0 - 3 * gamma_1) * (4 * gamma_0 + 3 * gamma_1) :=
    OrderedRing.mul_pos hdiff hsum
  grind

/-- Strict pre-horizon causal ordering `2 M_1 < 2 M_0 < 2 M < R_emit < R_col`:
    neither shell lies inside or on any horizon at emission or stopping. -/
theorem pre_horizon_causal_ordering
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (M M_1 delta alpha eps : R)
    (hM : 0 < M) (heps : 0 < eps) (hd : 0 < delta)
    (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hM1 : M_1 < M * (1 - delta * eps)) :
    let M_0 := M * (1 - delta * eps)
    let R_emit := 2 * M * (1 + alpha * eps)
    let R_col := 2 * M * (1 + eps)
    2 * M_1 < 2 * M_0 ∧ 2 * M_0 < 2 * M ∧ 2 * M < R_emit ∧ R_emit < R_col := by
  dsimp
  have hMeps : 0 < M * eps := OrderedRing.mul_pos hM heps
  have hdMeps : 0 < delta * (M * eps) := OrderedRing.mul_pos hd hMeps
  have haMeps : 0 < alpha * (M * eps) := OrderedRing.mul_pos ha0 hMeps
  have h1aMeps : 0 < (1 - alpha) * (M * eps) := OrderedRing.mul_pos (by grind) hMeps
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Exact cancellation of the outer envelope fraction `delta` in Theorem 1 Eq. (6):
    with `one_minus_M1 = delta * (2 + delta) * eps` and `X_h = delta * s` where `s^2 = eps`,
    `(one_minus_M1 - X_h^2) = 2 * X_h * s`, yielding `w_cross = s = sqrt(eps)`. -/
theorem horizon_crossing_delta_cancellation
    {R : Type} [CommRing R]
    (delta s eps : R) (hs : s * s = eps) :
    let one_minus_M1 := delta * (2 + delta) * eps
    let X_h := delta * s
    one_minus_M1 - X_h * X_h = 2 * X_h * s := by
  dsimp
  grind

/-- Exact integer-scaled check of Table 1's benchmark parameters `delta = 1/10, alpha = 9/20`:
    `3 * gamma_1 = 198/100 < 220/100 = 4 * gamma_0`. -/
theorem table1_benchmark_admissible :
    let delta_num := 10
    let alpha_num := 45
    let scale := 100
    3 * (alpha_num * scale + 2 * delta_num * scale + delta_num * delta_num) <
      4 * (alpha_num * scale + delta_num * scale) := by
  decide

end TwoShellPlanck
