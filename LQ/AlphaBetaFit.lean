import LQ.Basic

/-!
# Back-calculating α/β from two iso-effective schedules

If two schedules `(D₁, d₁)` and `(D₂, d₂)` (total dose, dose per fraction) with `D₁ ≠ D₂` are
taken to have the same effect, the LQ model leaves only one candidate for the α/β ratio,

`(D₂ d₂ - D₁ d₁) / (D₁ - D₂)`   (`alphaBetaFit`),

because for `x > 0` `BED x D₁ d₁ = BED x D₂ d₂` is the linear equation
`x (D₁ - D₂) = D₂ d₂ - D₁ d₁`; this candidate is an admissible α/β only if it is positive (see
below). The denominator is the difference of the two total doses. This file proves:

* for `x > 0` and `D₁ ≠ D₂`: the two schedules have the same BED iff `x = alphaBetaFit …`;
* for `D₁ = D₂`: whether the two schedules have the same BED does not depend on α/β at all
  (it holds for every `x > 0` iff `D₁ d₁ = D₂ d₂`, and otherwise for none), so the data do not
  determine α/β;
* a positive α/β exists iff `D₁ ≠ D₂` and `(D₂ d₂ - D₁ d₁)(D₁ - D₂) > 0`, or `D₁ = D₂` and
  `D₁ d₁ = D₂ d₂` (in which case every α/β works);
* sensitivity to the iso-effective total dose: if `D₁` is replaced by `D₁ + ε`, with
  `Δ = D₁ - D₂ ≠ 0` and `Δ + ε ≠ 0`, the back-calculated value changes by exactly
  `-D₂ (d₂ - d₁) ε / (Δ (Δ + ε))`. Writing `c = |D₂ (d₂ - d₁)|`, the size of the change is at
  least `c |ε| / (2 Δ²)` (for `|ε| < |Δ|`) and at most `2 c |ε| / Δ²` (for `|ε| ≤ |Δ| / 2`).
  Remark (not a separate formalized statement): if the two schedules are iso-effective for some
  `x > 0` and `d₁ ≥ 0`, then `c = |Δ| (x + d₁)` (by `BED_eq_iff_alphaBetaFit` and
  `alphaBetaFit_eq`), so for a given α/β these
  bounds are of order `(x + d₁) |ε| / |Δ|`. No limit statement is formalized.

All statements are about the arithmetic of the LQ model; they do not say which schedules are
in fact iso-effective, and no α/β value is proposed.
-/

namespace LQ

/-- The value `(D₂ d₂ - D₁ d₁) / (D₁ - D₂)` (meaningful for `D₁ ≠ D₂`). For `D₁ ≠ D₂` and
`x > 0`, the schedules `(D₁, d₁)` and `(D₂, d₂)` have the same BED iff `x` equals this value
(`BED_eq_iff_alphaBetaFit`); hence, for `D₁ ≠ D₂`, some positive α/β gives them the same BED
exactly when this value is positive, and none does if it is `≤ 0` (`exists_pos_BED_eq_iff`). It is an exact solution from two schedules, not a
statistical fit. -/
noncomputable def alphaBetaFit (D₁ d₁ D₂ d₂ : ℝ) : ℝ := (D₂ * d₂ - D₁ * d₁) / (D₁ - D₂)

/-- For `x > 0`: equal BED is the linear equation `x (D₁ - D₂) = D₂ d₂ - D₁ d₁`. -/
theorem BED_eq_iff_mul_sub {x : ℝ} (hx : 0 < x) (D₁ d₁ D₂ d₂ : ℝ) :
    BED x D₁ d₁ = BED x D₂ d₂ ↔ x * (D₁ - D₂) = D₂ * d₂ - D₁ * d₁ := by
  rw [BED_eq_div hx, BED_eq_div hx, div_left_inj₀ hx.ne']
  constructor <;> intro h <;> nlinarith

/-- Another form: `alphaBetaFit = D₂ (d₂ - d₁) / (D₁ - D₂) - d₁` (for `D₁ ≠ D₂`). -/
theorem alphaBetaFit_eq {D₁ D₂ : ℝ} (h : D₁ ≠ D₂) (d₁ d₂ : ℝ) :
    alphaBetaFit D₁ d₁ D₂ d₂ = D₂ * (d₂ - d₁) / (D₁ - D₂) - d₁ := by
  have h' : D₁ - D₂ ≠ 0 := sub_ne_zero.mpr h
  unfold alphaBetaFit
  field_simp
  ring

/-- **Back-calculation.** For `x > 0` and `D₁ ≠ D₂`: the two schedules have the same BED iff
`x = (D₂ d₂ - D₁ d₁) / (D₁ - D₂)`. -/
theorem BED_eq_iff_alphaBetaFit {x : ℝ} (hx : 0 < x) {D₁ D₂ : ℝ} (h : D₁ ≠ D₂) (d₁ d₂ : ℝ) :
    BED x D₁ d₁ = BED x D₂ d₂ ↔ x = alphaBetaFit D₁ d₁ D₂ d₂ := by
  have h' : D₁ - D₂ ≠ 0 := sub_ne_zero.mpr h
  rw [BED_eq_iff_mul_sub hx, alphaBetaFit, eq_div_iff h']

/-- **Equal total doses.** If `D₁ = D₂`, then for every `x > 0` the two schedules have the same
BED iff `D₁ d₁ = D₂ d₂`, a condition that does not involve α/β: either every α/β fits or none
does. -/
theorem BED_eq_iff_of_D_eq {x : ℝ} (hx : 0 < x) {D₁ D₂ : ℝ} (h : D₁ = D₂) (d₁ d₂ : ℝ) :
    BED x D₁ d₁ = BED x D₂ d₂ ↔ D₁ * d₁ = D₂ * d₂ := by
  rw [BED_eq_iff_mul_sub hx, h, sub_self, mul_zero]
  constructor <;> intro h2 <;> linarith

/-- For `D₁ ≠ D₂`: the back-calculated value is positive iff `(D₂ d₂ - D₁ d₁)(D₁ - D₂) > 0`. -/
theorem alphaBetaFit_pos_iff {D₁ D₂ : ℝ} (h : D₁ ≠ D₂) (d₁ d₂ : ℝ) :
    0 < alphaBetaFit D₁ d₁ D₂ d₂ ↔ 0 < (D₂ * d₂ - D₁ * d₁) * (D₁ - D₂) := by
  have h' : D₁ - D₂ ≠ 0 := sub_ne_zero.mpr h
  have hsq : 0 < (D₁ - D₂) ^ 2 := by positivity
  unfold alphaBetaFit
  constructor
  · intro hp
    have : 0 < (D₂ * d₂ - D₁ * d₁) / (D₁ - D₂) * (D₁ - D₂) ^ 2 := mul_pos hp hsq
    have e : (D₂ * d₂ - D₁ * d₁) / (D₁ - D₂) * (D₁ - D₂) ^ 2
        = (D₂ * d₂ - D₁ * d₁) * (D₁ - D₂) := by field_simp
    linarith
  · intro hp
    have e : (D₂ * d₂ - D₁ * d₁) / (D₁ - D₂)
        = (D₂ * d₂ - D₁ * d₁) * (D₁ - D₂) / (D₁ - D₂) ^ 2 := by field_simp
    rw [e]
    exact div_pos hp hsq

/-- **When a positive α/β exists.** Some `x > 0` gives the two schedules the same BED iff either
`D₁ ≠ D₂` and the back-calculated value is positive, or `D₁ = D₂` and `D₁ d₁ = D₂ d₂` (then every
`x > 0` works and α/β is not determined). -/
theorem exists_pos_BED_eq_iff (D₁ d₁ D₂ d₂ : ℝ) :
    (∃ x : ℝ, 0 < x ∧ BED x D₁ d₁ = BED x D₂ d₂) ↔
      (D₁ ≠ D₂ ∧ 0 < alphaBetaFit D₁ d₁ D₂ d₂) ∨ (D₁ = D₂ ∧ D₁ * d₁ = D₂ * d₂) := by
  by_cases h : D₁ = D₂
  · constructor
    · rintro ⟨x, hx, hb⟩
      exact Or.inr ⟨h, (BED_eq_iff_of_D_eq hx h d₁ d₂).mp hb⟩
    · rintro (⟨hne, _⟩ | ⟨_, hm⟩)
      · exact absurd h hne
      · exact ⟨1, one_pos, (BED_eq_iff_of_D_eq one_pos h d₁ d₂).mpr hm⟩
  · constructor
    · rintro ⟨x, hx, hb⟩
      refine Or.inl ⟨h, ?_⟩
      rw [← (BED_eq_iff_alphaBetaFit hx h d₁ d₂).mp hb]
      exact hx
    · rintro (⟨_, hp⟩ | ⟨heq, _⟩)
      · exact ⟨_, hp, (BED_eq_iff_alphaBetaFit hp h d₁ d₂).mpr rfl⟩
      · exact absurd heq h

/-- **Sensitivity, exact.** Replacing the total dose `D₁` by `D₁ + ε` (with `Δ = D₁ - D₂ ≠ 0`
and `Δ + ε ≠ 0`) changes the back-calculated value by `-D₂ (d₂ - d₁) ε / (Δ (Δ + ε))`. -/
theorem alphaBetaFit_sub {D₁ D₂ ε : ℝ} (h : D₁ - D₂ ≠ 0) (hε : D₁ + ε - D₂ ≠ 0) (d₁ d₂ : ℝ) :
    alphaBetaFit (D₁ + ε) d₁ D₂ d₂ - alphaBetaFit D₁ d₁ D₂ d₂ =
      -(D₂ * (d₂ - d₁) * ε) / ((D₁ - D₂) * (D₁ + ε - D₂)) := by
  unfold alphaBetaFit
  field_simp
  ring

/-- **Sensitivity, upper bound.** With `Δ = D₁ - D₂ ≠ 0` and `|ε| ≤ |Δ| / 2`, the absolute value
of the change of the back-calculated value is at most `2 |D₂ (d₂ - d₁)| |ε| / Δ²`. -/
theorem abs_alphaBetaFit_sub_le {D₁ D₂ ε : ℝ} (h : D₁ - D₂ ≠ 0)
    (hε : |ε| ≤ |D₁ - D₂| / 2) (d₁ d₂ : ℝ) :
    |alphaBetaFit (D₁ + ε) d₁ D₂ d₂ - alphaBetaFit D₁ d₁ D₂ d₂| ≤
      2 * |D₂ * (d₂ - d₁)| * |ε| / (D₁ - D₂) ^ 2 := by
  have hΔ : 0 < |D₁ - D₂| := abs_pos.mpr h
  have hlow : |D₁ - D₂| / 2 ≤ |D₁ + ε - D₂| := by
    have := abs_sub_abs_le_abs_sub (D₁ - D₂) (-ε)
    have e1 : D₁ - D₂ - -ε = D₁ + ε - D₂ := by ring
    rw [e1, abs_neg] at this
    linarith
  have hne : D₁ + ε - D₂ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hlow; linarith
  rw [alphaBetaFit_sub h hne, abs_div, abs_neg, abs_mul (D₂ * (d₂ - d₁)) ε,
    abs_mul (D₁ - D₂) (D₁ + ε - D₂), sq, ← abs_mul_abs_self (D₁ - D₂)]
  have hp : 0 < |D₁ - D₂| * |D₁ + ε - D₂| := mul_pos hΔ (by linarith)
  rw [div_le_div_iff₀ hp (mul_pos hΔ hΔ)]
  have hc : 0 ≤ |D₂ * (d₂ - d₁)| * |ε| := by positivity
  have : |D₁ - D₂| * |D₁ - D₂| ≤ 2 * (|D₁ - D₂| * |D₁ + ε - D₂|) := by nlinarith
  nlinarith

/-- **Sensitivity, lower bound.** With `Δ = D₁ - D₂ ≠ 0` and `|ε| < |Δ|`, the absolute value of
the change of the back-calculated value is at least `|D₂ (d₂ - d₁)| |ε| / (2 Δ²)`. The
hypothesis `|ε| < |Δ|` cannot simply be dropped (a remark, not a formalized statement): if
`D₂ (d₂ - d₁) ≠ 0`, this bound fails for `ε = 2Δ`. -/
theorem le_abs_alphaBetaFit_sub {D₁ D₂ ε : ℝ} (h : D₁ - D₂ ≠ 0) (hε : |ε| < |D₁ - D₂|)
    (d₁ d₂ : ℝ) :
    |D₂ * (d₂ - d₁)| * |ε| / (2 * (D₁ - D₂) ^ 2) ≤
      |alphaBetaFit (D₁ + ε) d₁ D₂ d₂ - alphaBetaFit D₁ d₁ D₂ d₂| := by
  have hΔ : 0 < |D₁ - D₂| := abs_pos.mpr h
  have hup : |D₁ + ε - D₂| ≤ 2 * |D₁ - D₂| := by
    have := abs_add_le (D₁ - D₂) ε
    have e1 : D₁ - D₂ + ε = D₁ + ε - D₂ := by ring
    rw [e1] at this
    linarith
  have hne : D₁ + ε - D₂ ≠ 0 := by
    intro h0
    have : |ε| = |D₁ - D₂| := by
      rw [show ε = -(D₁ - D₂) by linarith, abs_neg]
    linarith
  rw [alphaBetaFit_sub h hne, abs_div, abs_neg, abs_mul (D₂ * (d₂ - d₁)) ε,
    abs_mul (D₁ - D₂) (D₁ + ε - D₂), sq, ← abs_mul_abs_self (D₁ - D₂)]
  have hp : 0 < |D₁ - D₂| * |D₁ + ε - D₂| := mul_pos hΔ (abs_pos.mpr hne)
  rw [div_le_div_iff₀ (by positivity) hp]
  have hc : 0 ≤ |D₂ * (d₂ - d₁)| * |ε| := by positivity
  have : |D₁ - D₂| * |D₁ + ε - D₂| ≤ 2 * (|D₁ - D₂| * |D₁ - D₂|) := by nlinarith
  nlinarith

end LQ
