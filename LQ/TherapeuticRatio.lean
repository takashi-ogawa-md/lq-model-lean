import LQ.Conversion

/-!
# When is hypofractionation favourable?

The tumour receives fractions of `d` Gy and its BED is fixed at `B > 0` (α/β of the tumour
`x_T > 0`), so the total dose is `isoD x_T B d`. An organ at risk (α/β `x_O > 0`) receives the
fraction `δ > 0` of the tumour dose, i.e. total dose `δ · isoD x_T B d` in fractions of `δ d`.
Its BED, `oarBED`, satisfies the key identity

`oarBED e - oarBED d = δ B x_T (δ x_T - x_O)(e - d) / (x_O (x_T + d)(x_T + e))`,

so, as a function of the dose per fraction `d ≥ 0`, the organ-at-risk BED
* strictly rises iff `δ x_T > x_O`,
* strictly falls iff `δ x_T < x_O` (i.e. `δ < x_O / x_T`: hypofractionation spares the organ),
* does not depend on `d` iff `δ x_T = x_O`.
-/

namespace LQ

/-- BED of the organ at risk when the tumour BED is fixed at `B` and the organ receives the
fraction `δ` of the tumour dose. -/
noncomputable def oarBED (xT xO δ B d : ℝ) : ℝ := BED xO (δ * isoD xT B d) (δ * d)

/-- Closed form: `oarBED = δ B x_T (x_O + δ d) / (x_O (x_T + d))`. -/
theorem oarBED_eq {xT xO δ B d : ℝ} (hxT : 0 < xT) (hxO : 0 < xO) (hd : 0 ≤ d) :
    oarBED xT xO δ B d = δ * B * xT * (xO + δ * d) / (xO * (xT + d)) := by
  have h1 : xT + d ≠ 0 := by positivity
  unfold oarBED BED isoD
  field_simp

/-- Key identity. -/
theorem oarBED_sub {xT xO δ B d e : ℝ} (hxT : 0 < xT) (hxO : 0 < xO) (hd : 0 ≤ d)
    (he : 0 ≤ e) :
    oarBED xT xO δ B e - oarBED xT xO δ B d =
      δ * B * xT * (δ * xT - xO) * (e - d) / (xO * ((xT + d) * (xT + e))) := by
  have h1 : xT + d ≠ 0 := by positivity
  have h2 : xT + e ≠ 0 := by positivity
  rw [oarBED_eq hxT hxO hd, oarBED_eq hxT hxO he]
  field_simp
  ring

/-- The sign factor `δ B x_T / (x_O (x_T + d)(x_T + e))` is positive (for `δ > 0`, `B > 0`). -/
theorem oar_factor_pos {xT xO δ B d e : ℝ} (hxT : 0 < xT) (hxO : 0 < xO)
    (hδ : 0 < δ) (hB : 0 < B) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 < δ * B * xT / (xO * ((xT + d) * (xT + e))) := by
  positivity

/-- The key identity written as (factor) × ((δ x_T − x_O)(e − d)), with the factor
`δ B x_T / (x_O (x_T + d)(x_T + e))` (no sign assumption on `δ` or `B` here; the factor is
positive for `δ > 0`, `B > 0` by `oar_factor_pos`). -/
theorem oarBED_sub' {xT xO δ B d e : ℝ} (hxT : 0 < xT) (hxO : 0 < xO) (hd : 0 ≤ d)
    (he : 0 ≤ e) :
    oarBED xT xO δ B e - oarBED xT xO δ B d =
      (δ * B * xT / (xO * ((xT + d) * (xT + e)))) * ((δ * xT - xO) * (e - d)) := by
  rw [oarBED_sub hxT hxO hd he]
  field_simp

/-- **Organ BED rises with the dose per fraction** (hypofractionation unfavourable) iff
`δ x_T > x_O`. -/
theorem oarBED_strictMonoOn_iff {xT xO δ B : ℝ} (hxT : 0 < xT) (hxO : 0 < xO) (hδ : 0 < δ)
    (hB : 0 < B) :
    StrictMonoOn (fun d => oarBED xT xO δ B d) (Set.Ici 0) ↔ xO < δ * xT := by
  constructor
  · intro h
    have h01 := h (show (0 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
      (by norm_num)
    simp only at h01
    have e := oarBED_sub' (δ := δ) (B := B) hxT hxO (le_refl (0 : ℝ)) zero_le_one
    have hf := oar_factor_pos (δ := δ) (B := B) hxT hxO hδ hB (le_refl (0 : ℝ)) zero_le_one
    by_contra hc
    rw [not_lt] at hc
    have : (δ * B * xT / (xO * ((xT + 0) * (xT + 1)))) * ((δ * xT - xO) * (1 - 0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hf.le (by nlinarith)
    linarith
  · intro hc d hd e he hde
    simp only [Set.mem_Ici] at hd he
    have eq := oarBED_sub' (δ := δ) (B := B) hxT hxO hd he
    have hf := oar_factor_pos (δ := δ) (B := B) hxT hxO hδ hB hd he
    have : 0 < (δ * B * xT / (xO * ((xT + d) * (xT + e)))) * ((δ * xT - xO) * (e - d)) :=
      mul_pos hf (mul_pos (by linarith) (by linarith))
    show oarBED xT xO δ B d < oarBED xT xO δ B e
    linarith

/-- **Organ BED falls with the dose per fraction** (hypofractionation favourable) iff
`δ x_T < x_O`. -/
theorem oarBED_strictAntiOn_iff {xT xO δ B : ℝ} (hxT : 0 < xT) (hxO : 0 < xO) (hδ : 0 < δ)
    (hB : 0 < B) :
    StrictAntiOn (fun d => oarBED xT xO δ B d) (Set.Ici 0) ↔ δ * xT < xO := by
  constructor
  · intro h
    have h01 := h (show (0 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
      (by norm_num)
    simp only at h01
    have e := oarBED_sub' (δ := δ) (B := B) hxT hxO (le_refl (0 : ℝ)) zero_le_one
    have hf := oar_factor_pos (δ := δ) (B := B) hxT hxO hδ hB (le_refl (0 : ℝ)) zero_le_one
    by_contra hc
    rw [not_lt] at hc
    have : 0 ≤ (δ * B * xT / (xO * ((xT + 0) * (xT + 1)))) * ((δ * xT - xO) * (1 - 0)) :=
      mul_nonneg hf.le (by nlinarith)
    linarith
  · intro hc d hd e he hde
    simp only [Set.mem_Ici] at hd he
    have eq := oarBED_sub' (δ := δ) (B := B) hxT hxO hd he
    have hf := oar_factor_pos (δ := δ) (B := B) hxT hxO hδ hB hd he
    have : (δ * B * xT / (xO * ((xT + d) * (xT + e)))) * ((δ * xT - xO) * (e - d)) < 0 :=
      mul_neg_of_pos_of_neg hf (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    show oarBED xT xO δ B e < oarBED xT xO δ B d
    linarith

/-- **Hypofractionation favourable** iff `δ < x_O / x_T`. -/
theorem hypofractionation_favourable_iff {xT xO δ B : ℝ} (hxT : 0 < xT) (hxO : 0 < xO)
    (hδ : 0 < δ) (hB : 0 < B) :
    StrictAntiOn (fun d => oarBED xT xO δ B d) (Set.Ici 0) ↔ δ < xO / xT := by
  rw [oarBED_strictAntiOn_iff hxT hxO hδ hB, lt_div_iff₀ hxT]

/-- **Organ BED independent of the fractionation** iff `δ x_T = x_O`. -/
theorem oarBED_const_iff {xT xO δ B : ℝ} (hxT : 0 < xT) (hxO : 0 < xO) (hδ : 0 < δ)
    (hB : 0 < B) :
    (∀ d e : ℝ, 0 ≤ d → 0 ≤ e → oarBED xT xO δ B d = oarBED xT xO δ B e) ↔ δ * xT = xO := by
  constructor
  · intro h
    have e := oarBED_sub' (δ := δ) (B := B) hxT hxO (le_refl (0 : ℝ)) zero_le_one
    rw [h 1 0 zero_le_one le_rfl, sub_self] at e
    have hf := oar_factor_pos (δ := δ) (B := B) hxT hxO hδ hB (le_refl (0 : ℝ)) zero_le_one
    rcases mul_eq_zero.mp e.symm with h0 | h0
    · exact absurd h0 hf.ne'
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · linarith
      · norm_num at h1
  · intro hc d e hd he
    have eq := oarBED_sub' (δ := δ) (B := B) hxT hxO hd he
    rw [hc, sub_self, zero_mul, mul_zero] at eq
    linarith

end LQ
