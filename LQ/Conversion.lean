import LQ.Basic

/-!
# Converting between fractionation schedules (same α/β ratio)

* `isoD x B d = B / (1 + d/x)` : the total dose that gives BED `B` with dose per fraction `d`.
* `convert x d₁ d₂ D = D (d₁ + x) / (d₂ + x)` : the total dose in fractions of `d₂` Gy that is
  iso-effective (same BED, same α/β ratio `x`) with the total dose `D` given in fractions of
  `d₁` Gy. `EQD2` is the special case `d₂ = 2`.

Conversions with one and the same α/β ratio can be undone and composed in any order. With
different α/β ratios this can fail (`convert_path_dependent` is one counterexample).

The converted total dose is a real number; it need not correspond to a whole number of
fractions of the new size. A dose per fraction `d = 0` with a positive total dose is an
algebraic boundary case, not a deliverable schedule.
-/

namespace LQ

/-- Total dose giving BED `B` at dose per fraction `d`. -/
noncomputable def isoD (x B d : ℝ) : ℝ := B / (1 + d / x)

/-- Total dose in `d₂`-Gy fractions iso-effective with `D` in `d₁`-Gy fractions. -/
noncomputable def convert (x d₁ d₂ D : ℝ) : ℝ := D * (d₁ + x) / (d₂ + x)

/-- `isoD` really gives the BED `B` (for `x > 0`, `d ≥ 0`). -/
theorem BED_isoD {x d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (B : ℝ) : BED x (isoD x B d) d = B := by
  have h : (1 + d / x) ≠ 0 := by positivity
  unfold BED isoD
  field_simp

/-- `isoD` is the only total dose giving BED `B` at dose per fraction `d`. -/
theorem isoD_unique {x d D B : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (h : BED x D d = B) :
    D = isoD x B d := by
  have h1 : (1 + d / x) ≠ 0 := by positivity
  unfold BED at h
  unfold isoD
  rw [← h]
  field_simp

/-- For the same biological effect (same BED `B > 0`, α/β `x > 0`), the larger the dose per
fraction, the smaller the total dose. -/
theorem isoD_strictAntiOn {x B : ℝ} (hx : 0 < x) (hB : 0 < B) :
    StrictAntiOn (fun d => isoD x B d) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ h
  simp only [Set.mem_Ici] at hd₁ hd₂
  simp only [isoD]
  have h1 : 0 < 1 + d₁ / x := by positivity
  have h2 : 1 + d₁ / x < 1 + d₂ / x := by
    have := div_lt_div_of_pos_right h hx
    linarith
  exact div_lt_div_of_pos_left hB h1 h2

/-- The converted schedule has the same BED as the original one. -/
theorem BED_convert {x d₁ d₂ : ℝ} (hx : 0 < x) (hd₂ : 0 ≤ d₂) (D : ℝ) :
    BED x (convert x d₁ d₂ D) d₂ = BED x D d₁ := by
  have h : d₂ + x ≠ 0 := by positivity
  rw [BED_eq_div hx, BED_eq_div hx]
  unfold convert
  field_simp

/-- `EQD2` is the conversion to 2-Gy fractions. -/
theorem EQD2_eq_convert {x : ℝ} (hx : 0 < x) (D d : ℝ) : EQD2 x D d = convert x d 2 D := by
  rw [EQD2_eq hx]; rfl

/-- `EQD_r` is the conversion to `r`-Gy fractions. -/
theorem EQD_eq_convert {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (D d : ℝ) :
    EQD x r D d = convert x d r D := by
  rw [EQD_eq hx hr]; rfl

/-- Converting there and back gives the original dose (same α/β ratio). -/
theorem convert_convert {x d₁ d₂ : ℝ} (hx : 0 < x) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (D : ℝ) :
    convert x d₂ d₁ (convert x d₁ d₂ D) = D := by
  have h1 : d₁ + x ≠ 0 := by positivity
  have h2 : d₂ + x ≠ 0 := by positivity
  unfold convert
  field_simp

/-- Converting `d₁ → d₂ → d₃` is the same as converting `d₁ → d₃` directly: the intermediate
schedule does not matter (same α/β ratio). -/
theorem convert_trans {x d₁ d₂ d₃ : ℝ} (hx : 0 < x) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) (D : ℝ) :
    convert x d₂ d₃ (convert x d₁ d₂ D) = convert x d₁ d₃ D := by
  have h2 : d₂ + x ≠ 0 := by positivity
  have h3 : d₃ + x ≠ 0 := by positivity
  unfold convert
  field_simp

/-- Converting to the same fraction size changes nothing (for `d + x ≠ 0`, e.g. `x > 0`,
`d ≥ 0`). -/
theorem convert_self (x d D : ℝ) (h : d + x ≠ 0) : convert x d d D = D := by
  unfold convert; field_simp

/-- Two schedules are iso-effective (same α/β ratio) iff one is the conversion of the other. -/
theorem BED_eq_iff_convert {x d₁ d₂ : ℝ} (hx : 0 < x) (hd₂ : 0 ≤ d₂) (D₁ D₂ : ℝ) :
    BED x D₁ d₁ = BED x D₂ d₂ ↔ D₂ = convert x d₁ d₂ D₁ := by
  have h : d₂ + x ≠ 0 := by positivity
  have hx' : x ≠ 0 := hx.ne'
  rw [BED_eq_div hx, BED_eq_div hx]
  unfold convert
  constructor
  · intro e
    field_simp at e ⊢
    linarith
  · intro e
    rw [e]
    field_simp

/-- The hypothesis "same α/β ratio" is needed: 60 Gy in 3-Gy fractions converted to 2-Gy
fractions with α/β = 2 (75 Gy) and back to 3-Gy fractions with α/β = 10 does not return
60 Gy. -/
theorem convert_path_dependent : convert 10 2 3 (convert 2 3 2 60) ≠ 60 := by
  norm_num [convert]

end LQ
