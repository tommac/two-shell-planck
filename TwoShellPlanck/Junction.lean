/-
  TwoShellPlanck/Junction.lean

  Zero-dependency Lean 4.35.0 formalization of Section 2 (Lemma 1 & Theorem 2 drift bound):
  1. `dtr_conjugate_invariant`: From `beta_m^2 - u^2 = f_m` and `beta_p^2 - u^2 = f_p`,
     proves the division-free Dray-'t Hooft-Redmount identity
     `(beta_m + u) * (f_p * (beta_m - u)) = (beta_p + u) * (f_m * (beta_p - u))`,
     i.e. `(beta_m + u) / (beta_p + u) = (f_m / f_p) * (beta_p - u) / (beta_m - u)`.
  2. `stopping_metric_law`: Conservation of `(beta_m + u) / (beta_p + u)` from incoming
     velocity `u_in` to instantaneous rest (`u_out = 0`, where `beta_{m,out}^2 = f_1` and
     `beta_{p,out}^2 = f_p`) implies `f_1 * (beta_{p,in} + u_in)^2 = f_p * (beta_{m,in} + u_in)^2`.
  3. `stopping_conjugate_exact`: Eliminating `beta + u_in` via `f = beta^2 - u_in^2` and
     cancelling `f_p > 0` gives `f_1 * f_p * (beta_{m,in} - u_in)^2 = f_0^2 * (beta_{p,in} - u_in)^2`.
  4. `infall_from_rest_sum`: Starting from rest at infinity (`R * (beta_m - beta_p) = m` and
     `R * (beta_m^2 - beta_p^2) = 2 * m` with `m > 0`) forces `beta_m + beta_p = 2`.
  5. `smooth_pulse_drift_bound` (Theorem 2): For any infalling shell (`u = -x` with `x >= 0`)
     in an untrapped Vaidya region (`f_m >= 0`, `beta_m >= 0`), `x * f_m <= (beta_m + x) * f_m`,
     proving `|dR / du_-| <= f_-`.
-/

namespace TwoShellPlanck

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

private theorem eq_zero_of_pos_mul_eq_zero
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    {a b : R} (ha : 0 < a) (hab : a * b = 0) : b = 0 := by
  by_cases hb1 : 0 < b
  · have hp : 0 < a * b := OrderedRing.mul_pos ha hb1
    grind
  · by_cases hb2 : b < 0
    · have hmb : 0 < -b := by grind
      have hp : 0 < a * (-b) := OrderedRing.mul_pos ha hmb
      grind
    · grind

/-- Division-free Dray-'t Hooft-Redmount conjugate identity (Lemma 1):
    `(beta_m + u) / (beta_p + u) = (f_m / f_p) * (beta_p - u) / (beta_m - u)`. -/
theorem dtr_conjugate_invariant
    {R : Type} [CommRing R]
    (beta_m beta_p u f_m f_p : R)
    (hm : beta_m * beta_m - u * u = f_m)
    (hp : beta_p * beta_p - u * u = f_p) :
    (beta_m + u) * (f_p * (beta_m - u)) = (beta_p + u) * (f_m * (beta_p - u)) := by
  grind

/-- Exact stopping metric relation from Lemma 1 when `u_out = 0`:
    `beta_{m,out} * (beta_{p,in} + u_in) = beta_{p,out} * (beta_{m,in} + u_in)` implies
    `f_1 * (beta_{p,in} + u_in)^2 = f_p * (beta_{m,in} + u_in)^2`. -/
theorem stopping_metric_law
    {R : Type} [CommRing R]
    (beta_m_in beta_p_in u_in beta_m_out beta_p_out f_1 f_p : R)
    (h_inv : beta_m_out * (beta_p_in + u_in) = beta_p_out * (beta_m_in + u_in))
    (hm_out : beta_m_out * beta_m_out = f_1)
    (hp_out : beta_p_out * beta_p_out = f_p) :
    f_1 * (beta_p_in + u_in) * (beta_p_in + u_in) =
      f_p * (beta_m_in + u_in) * (beta_m_in + u_in) := by
  have hsq :
      (beta_m_out * (beta_p_in + u_in)) * (beta_m_out * (beta_p_in + u_in)) =
        (beta_p_out * (beta_m_in + u_in)) * (beta_p_out * (beta_m_in + u_in)) := by
    rw [h_inv]
  grind

/-- Exact cancellation of `f_p > 0` in the conjugate stopping polynomial:
    `f_1 * f_p * (beta_{m,in} - u_in)^2 = f_0^2 * (beta_{p,in} - u_in)^2`. -/
theorem stopping_conjugate_exact
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (beta_m_in beta_p_in u_in f_0 f_1 f_p : R)
    (hfp : 0 < f_p)
    (hm_in : beta_m_in * beta_m_in - u_in * u_in = f_0)
    (hp_in : beta_p_in * beta_p_in - u_in * u_in = f_p)
    (h_stop : f_1 * (beta_p_in + u_in) * (beta_p_in + u_in) =
                f_p * (beta_m_in + u_in) * (beta_m_in + u_in)) :
    f_1 * f_p * (beta_m_in - u_in) * (beta_m_in - u_in) =
      f_0 * f_0 * (beta_p_in - u_in) * (beta_p_in - u_in) := by
  have hmul :
      f_p * (f_1 * f_p * (beta_m_in - u_in) * (beta_m_in - u_in) -
              f_0 * f_0 * (beta_p_in - u_in) * (beta_p_in - u_in)) =
        (f_1 * (beta_p_in + u_in) * (beta_p_in + u_in) -
          f_p * (beta_m_in + u_in) * (beta_m_in + u_in)) *
          ((beta_p_in - u_in) * (beta_p_in - u_in) * (beta_m_in - u_in) * (beta_m_in - u_in)) := by
    grind
  have hzero :
      f_p * (f_1 * f_p * (beta_m_in - u_in) * (beta_m_in - u_in) -
              f_0 * f_0 * (beta_p_in - u_in) * (beta_p_in - u_in)) = 0 := by
    rw [h_stop] at hmul
    grind
  have hdiff := eq_zero_of_pos_mul_eq_zero hfp hzero
  grind

/-- Infall of the outer dust shell from rest at infinity (`M - M_0 = m_env`):
    `R_col * (beta_m - beta_p) = m_env` and `R_col * (beta_m^2 - beta_p^2) = 2 * m_env`
    with `m_env > 0` imply `beta_m + beta_p = 2`. -/
theorem infall_from_rest_sum
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (R_col m_env beta_m beta_p : R)
    (hm : 0 < m_env)
    (hdiff : R_col * (beta_m - beta_p) = m_env)
    (hsq : R_col * (beta_m * beta_m - beta_p * beta_p) = 2 * m_env) :
    beta_m + beta_p = 2 := by
  have hfac : m_env * (beta_m + beta_p - 2) = 0 := by grind
  have hz := eq_zero_of_pos_mul_eq_zero hm hfac
  grind

/-- Theorem 2 inward radial drift bound during a smooth finite-duration radiation pulse:
    for `u = -x` (`x >= 0`), `beta_m >= 0`, and `f_m >= 0`, `x * f_m <= (beta_m + x) * f_m`,
    i.e. `|dR / du_-| = x * f_m / (beta_m + x) <= f_m`. -/
theorem smooth_pulse_drift_bound
    {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (x beta_m f_m : R)
    (_hx : 0 ≤ x) (hb : 0 ≤ beta_m) (hf : 0 ≤ f_m) :
    x * f_m ≤ (beta_m + x) * f_m := by
  have hbf : 0 ≤ beta_m * f_m := OrderedRing.mul_nonneg hb hf
  grind

end TwoShellPlanck
