module

public import Mathlib

/-!
# Basic definitions of the linear-quadratic (LQ) model

Notation (all real numbers):
* `x` : the α/β ratio (Gy). The definitions are meant for `0 < x`, and every theorem that needs
  it assumes `0 < x`. A few algebraic identities (`BED_eq`, `BED_add`, …) hold for every real `x`
  (at `x = 0` by Lean's convention that division by zero gives zero) but are meaningful only for `0 < x`.
* `D` : total dose (Gy) received by the tissue or organ in question.
* `d` : dose per fraction (Gy) received by that tissue or organ (not necessarily the prescribed
  dose per fraction).

Definitions:
* `BED x D d = D (1 + d/x)` (biologically effective dose),
* `EQD x r D d = BED x D d / (1 + r/x)` (equivalent dose in fractions of `r` Gy),
* `EQD2 x D d = EQD x 2 D d` (equivalent dose in 2-Gy fractions).

Only the LQ arithmetic is formalized: no time factor (repopulation), no incomplete repair,
no high-dose modification (LQ-L and similar models).
-/

namespace LQ

@[expose] public section

/-- Biologically effective dose `BED = D (1 + d/x)` for total dose `D`, dose per fraction `d`
and α/β ratio `x`. -/
noncomputable def BED (x D d : ℝ) : ℝ := D * (1 + d / x)

/-- Equivalent dose in fractions of `r` Gy: `EQD_r = BED / (1 + r/x)`. -/
noncomputable def EQD (x r D d : ℝ) : ℝ := BED x D d / (1 + r / x)

/-- Equivalent dose in 2-Gy fractions: `EQD2 = BED / (1 + 2/x)`. -/
noncomputable def EQD2 (x D d : ℝ) : ℝ := EQD x 2 D d

/-- `BED = D + D d / x` (no hypothesis needed). -/
theorem BED_eq (x D d : ℝ) : BED x D d = D + D * d / x := by
  unfold BED; ring

/-- For `x > 0`: `BED = D (d + x) / x`. -/
theorem BED_eq_div {x : ℝ} (hx : 0 < x) (D d : ℝ) : BED x D d = D * (d + x) / x := by
  unfold BED; field_simp; ring

/-- For `x > 0` and `r ≥ 0`: `EQD_r = D (d + x) / (r + x)`. -/
theorem EQD_eq {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (D d : ℝ) :
    EQD x r D d = D * (d + x) / (r + x) := by
  have h1 : r + x ≠ 0 := by positivity
  unfold EQD BED
  field_simp
  ring

/-- For `x > 0`: `EQD2 = D (d + x) / (2 + x)`. -/
theorem EQD2_eq {x : ℝ} (hx : 0 < x) (D d : ℝ) : EQD2 x D d = D * (d + x) / (2 + x) :=
  EQD_eq hx (by norm_num) D d

/-- `EQD2 = BED / (1 + 2/x)` (the usual textbook formula, true by definition). -/
theorem EQD2_eq_BED_div (x D d : ℝ) : EQD2 x D d = BED x D d / (1 + 2 / x) := rfl

/-- For `x > 0`: `BED = EQD2 · (1 + 2/x)`. -/
theorem BED_eq_EQD2_mul {x : ℝ} (hx : 0 < x) (D d : ℝ) :
    BED x D d = EQD2 x D d * (1 + 2 / x) := by
  have h : (1 + 2 / x) ≠ 0 := by positivity
  rw [EQD2_eq_BED_div, div_mul_cancel₀ _ h]

/-- Fractions of exactly `r` Gy: the equivalent dose in `r`-Gy fractions is the physical dose. -/
theorem EQD_self {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (D : ℝ) : EQD x r D r = D := by
  have h1 : r + x ≠ 0 := by positivity
  rw [EQD_eq hx hr]
  field_simp

/-- Fractions of exactly 2 Gy: `EQD2 = D`, whatever the (positive) α/β ratio. -/
theorem EQD2_two {x : ℝ} (hx : 0 < x) (D : ℝ) : EQD2 x D 2 = D :=
  EQD_self hx (by norm_num) D

/-- For a fixed α/β ratio, two schedules have the same BED if and only if they have the same
EQD2. -/
theorem BED_eq_iff_EQD2_eq {x : ℝ} (hx : 0 < x) (D₁ d₁ D₂ d₂ : ℝ) :
    BED x D₁ d₁ = BED x D₂ d₂ ↔ EQD2 x D₁ d₁ = EQD2 x D₂ d₂ := by
  have h : (1 + 2 / x) ≠ 0 := by positivity
  rw [EQD2_eq_BED_div, EQD2_eq_BED_div]
  exact (div_left_inj₀ h).symm

/-- For a fixed α/β ratio, BED order and EQD2 order agree. -/
theorem BED_le_iff_EQD2_le {x : ℝ} (hx : 0 < x) (D₁ d₁ D₂ d₂ : ℝ) :
    BED x D₁ d₁ ≤ BED x D₂ d₂ ↔ EQD2 x D₁ d₁ ≤ EQD2 x D₂ d₂ := by
  have h : 0 < (1 + 2 / x) := by positivity
  rw [EQD2_eq_BED_div, EQD2_eq_BED_div]
  exact (div_le_div_iff_of_pos_right h).symm

/-- BED is additive in the total dose (same dose per fraction). -/
theorem BED_add (x D₁ D₂ d : ℝ) : BED x (D₁ + D₂) d = BED x D₁ d + BED x D₂ d := by
  unfold BED; ring

/-- BED is proportional to the total dose (same dose per fraction). -/
theorem BED_smul (x c D d : ℝ) : BED x (c * D) d = c * BED x D d := by
  unfold BED; ring

/-- EQD2 is additive in the total dose (same dose per fraction). -/
theorem EQD2_add (x D₁ D₂ d : ℝ) : EQD2 x (D₁ + D₂) d = EQD2 x D₁ d + EQD2 x D₂ d := by
  unfold EQD2 EQD; rw [BED_add, add_div]

/-- EQD2 is proportional to the total dose (same dose per fraction). -/
theorem EQD2_smul (x c D d : ℝ) : EQD2 x (c * D) d = c * EQD2 x D d := by
  unfold EQD2 EQD; rw [BED_smul, mul_div_assoc]

/-- For `x > 0` and `D > 0`, BED rises strictly with the dose per fraction. -/
theorem BED_strictMono_d {x D : ℝ} (hx : 0 < x) (hD : 0 < D) :
    StrictMono (fun d => BED x D d) := by
  intro d₁ d₂ h
  simp only [BED]
  have : d₁ / x < d₂ / x := div_lt_div_of_pos_right h hx
  nlinarith

/-- For `x > 0` and `D > 0`, EQD2 rises strictly with the dose per fraction. -/
theorem EQD2_strictMono_d {x D : ℝ} (hx : 0 < x) (hD : 0 < D) :
    StrictMono (fun d => EQD2 x D d) := by
  intro d₁ d₂ h
  have h2 : 0 < (1 + 2 / x) := by positivity
  simp only [EQD2_eq_BED_div]
  exact div_lt_div_of_pos_right (BED_strictMono_d hx hD h) h2

/-- For `x > 0`, `D > 0` and `d ≥ 0`, BED is positive. -/
theorem BED_pos {x D d : ℝ} (hx : 0 < x) (hD : 0 < D) (hd : 0 ≤ d) : 0 < BED x D d := by
  unfold BED; positivity

/-- For `x > 0`, `D > 0` and `d ≥ 0`, EQD2 is positive. -/
theorem EQD2_pos {x D d : ℝ} (hx : 0 < x) (hD : 0 < D) (hd : 0 ≤ d) : 0 < EQD2 x D d := by
  rw [EQD2_eq hx]; positivity

end

end LQ
