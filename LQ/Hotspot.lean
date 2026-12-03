import LQ.TherapeuticRatio

/-!
# Hypofractionation and hotspots (worked example: breast schedules)

The results hold for any tissue and any pair of schedules (under the hypotheses stated in each
theorem); the breast schedules (26 Gy/5
fractions versus 40 Gy/15 fractions) are used only as the example.

**Setting.** One tissue with α/β ratio `x > 0`. A schedule delivers the total dose `D` in
fractions of `d` Gy. A hotspot receives `δ` times the prescribed dose (`δ > 0`; for example
`δ = 1.07` for a 107 % hotspot), i.e. the total dose `δ D` in fractions of `δ d`, so its BED is
`BED x (δ D) (δ d) = δ D + δ² D d / x`. The quadratic term grows with `δ²`, not with `δ`
("double trouble"): the signed difference between the hotspot BED and `δ` times the nominal
BED is `δ (δ - 1) D d / x`, which is positive for `x, D, d > 0` and `δ > 1`, zero for `D = 0`,
`d = 0` or `δ = 1`, and negative for `0 < δ < 1` (with `x, D, d > 0`).

**Isoeffective schedules.** If the nominal BED is fixed at `B > 0` (total dose `isoD x B d`),
this is the organ-at-risk setting of `TherapeuticRatio.lean` with `x_T = x_O = x`, so, as a
function of the dose per fraction `d ≥ 0`, the hotspot BED
* strictly rises iff `1 < δ` (within the model, hypofractionation raises the BED of every
  hotspot with `δ > 1`),
* strictly falls iff `δ < 1` (cold spot),
* does not depend on `d` iff `δ = 1`.

**Two given schedules.** For schedules `(D₁, d₁)` (e.g. 26 Gy/5 fractions) and `(D₂, d₂)`
(the comparison schedule, e.g. 40 Gy/15 fractions, itself moderately hypofractionated) that
need not be exactly isoeffective, with the same `x` and the same hotspot factor `δ` for both,

`BED(δ D₁, δ d₁) - BED(δ D₂, δ d₂) = δ ((D₁ - D₂) + δ (D₁ d₁ - D₂ d₂) / x)`.

If `D₂ d₂ < D₁ d₁` this is `δ (D₁ d₁ - D₂ d₂)/x · (δ - t)` with the threshold

`t = hotspotThreshold x D₁ d₁ D₂ d₂ = x (D₂ - D₁) / (D₁ d₁ - D₂ d₂)`,

so (for `x > 0`, `δ > 0` and `D₂ d₂ < D₁ d₁`) the hotspot of schedule 1 has a strictly larger
BED (and EQD2) iff `t < δ`, the same BED iff `δ = t`, and a strictly smaller one iff `δ < t`.
(If `D₁ d₁ < D₂ d₂`, exchange the roles of the two schedules.)
-/

namespace LQ

/-- Hotspot threshold for two schedules `(D₁, d₁)` and `(D₂, d₂)` with the same α/β `x`:
`x (D₂ - D₁) / (D₁ d₁ - D₂ d₂)`. -/
noncomputable def hotspotThreshold (x D₁ d₁ D₂ d₂ : ℝ) : ℝ :=
  x * (D₂ - D₁) / (D₁ * d₁ - D₂ * d₂)

/-- BED of a hotspot receiving `δ` times the dose: `BED(δ D, δ d) = δ D + δ² D d / x`
(no hypothesis needed). -/
theorem hotspot_BED_eq (x δ D d : ℝ) :
    BED x (δ * D) (δ * d) = δ * D + δ ^ 2 * D * d / x := by
  unfold BED; ring

/-- **Double trouble.** The signed difference between the hotspot BED and `δ` times the nominal
BED is `δ (δ - 1) D d / x` (an identity with no hypothesis; for `x, D, d > 0` it is positive for
a hotspot `δ > 1` and negative for `0 < δ < 1`; it is zero if `D = 0` or `d = 0`). -/
theorem hotspot_BED_sub_mul (x δ D d : ℝ) :
    BED x (δ * D) (δ * d) - δ * BED x D d = δ * (δ - 1) * D * d / x := by
  unfold BED; ring

/-- **Isoeffective schedules, hotspot.** Nominal BED fixed at `B > 0` (total dose
`isoD x B d`): the BED of a hotspot receiving `δ` times the dose rises strictly with the dose
per fraction `d ≥ 0` iff `1 < δ`. -/
theorem hotspot_strictMonoOn_iff {x δ B : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hB : 0 < B) :
    StrictMonoOn (fun d => BED x (δ * isoD x B d) (δ * d)) (Set.Ici 0) ↔ 1 < δ := by
  show StrictMonoOn (fun d => oarBED x x δ B d) (Set.Ici 0) ↔ 1 < δ
  rw [oarBED_strictMonoOn_iff hx hx hδ hB]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Isoeffective schedules, cold spot.** Nominal BED fixed at `B > 0`: the BED of a region
receiving `δ` times the dose falls strictly with the dose per fraction `d ≥ 0` iff `δ < 1`. -/
theorem coldspot_strictAntiOn_iff {x δ B : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hB : 0 < B) :
    StrictAntiOn (fun d => BED x (δ * isoD x B d) (δ * d)) (Set.Ici 0) ↔ δ < 1 := by
  show StrictAntiOn (fun d => oarBED x x δ B d) (Set.Ici 0) ↔ δ < 1
  rw [oarBED_strictAntiOn_iff hx hx hδ hB]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Isoeffective schedules, no dependence.** Nominal BED fixed at `B > 0`: the BED of a region
receiving `δ` times the dose does not depend on the dose per fraction `d ≥ 0` iff `δ = 1`. -/
theorem hotspot_const_iff {x δ B : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hB : 0 < B) :
    (∀ d e : ℝ, 0 ≤ d → 0 ≤ e →
        BED x (δ * isoD x B d) (δ * d) = BED x (δ * isoD x B e) (δ * e)) ↔ δ = 1 := by
  show (∀ d e : ℝ, 0 ≤ d → 0 ≤ e → oarBED x x δ B d = oarBED x x δ B e) ↔ δ = 1
  rw [oarBED_const_iff hx hx hδ hB]
  constructor
  · intro h
    exact mul_right_cancel₀ hx.ne' (h.trans (one_mul x).symm)
  · intro h; rw [h, one_mul]

/-- **Comparison identity** for the hotspots of two schedules (no hypothesis needed):
`BED(δ D₁, δ d₁) - BED(δ D₂, δ d₂) = δ ((D₁ - D₂) + δ (D₁ d₁ - D₂ d₂) / x)`. -/
theorem hotspot_BED_sub (x δ D₁ d₁ D₂ d₂ : ℝ) :
    BED x (δ * D₁) (δ * d₁) - BED x (δ * D₂) (δ * d₂) =
      δ * ((D₁ - D₂) + δ * (D₁ * d₁ - D₂ * d₂) / x) := by
  unfold BED; ring

/-- The comparison identity written with the threshold: for `x > 0` and `D₁ d₁ ≠ D₂ d₂`,
`BED(δ D₁, δ d₁) - BED(δ D₂, δ d₂) = δ (D₁ d₁ - D₂ d₂) / x · (δ - t)`. -/
theorem hotspot_BED_sub_threshold {x : ℝ} (hx : 0 < x) {D₁ d₁ D₂ d₂ : ℝ}
    (hP : D₁ * d₁ - D₂ * d₂ ≠ 0) (δ : ℝ) :
    BED x (δ * D₁) (δ * d₁) - BED x (δ * D₂) (δ * d₂) =
      δ * (D₁ * d₁ - D₂ * d₂) / x * (δ - hotspotThreshold x D₁ d₁ D₂ d₂) := by
  have hx' : x ≠ 0 := hx.ne'
  rw [hotspot_BED_sub]
  unfold hotspotThreshold
  field_simp
  ring

/-- **Threshold theorem (hotspot of schedule 1 worse).** For `x > 0`, `δ > 0` and
`D₂ d₂ < D₁ d₁`: the hotspot of schedule 1 has a strictly larger BED than the hotspot of
schedule 2 iff `x (D₂ - D₁) / (D₁ d₁ - D₂ d₂) < δ`. -/
theorem hotspot_BED_lt_iff_threshold_lt {x δ D₁ d₁ D₂ d₂ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hP : D₂ * d₂ < D₁ * d₁) :
    BED x (δ * D₂) (δ * d₂) < BED x (δ * D₁) (δ * d₁) ↔
      hotspotThreshold x D₁ d₁ D₂ d₂ < δ := by
  have hP' : 0 < D₁ * d₁ - D₂ * d₂ := sub_pos.mpr hP
  have e := hotspot_BED_sub_threshold hx hP'.ne' δ
  have hf : 0 < δ * (D₁ * d₁ - D₂ * d₂) / x := by positivity
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have : δ * (D₁ * d₁ - D₂ * d₂) / x * (δ - hotspotThreshold x D₁ d₁ D₂ d₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hf.le (by linarith)
    linarith
  · intro h
    have : 0 < δ * (D₁ * d₁ - D₂ * d₂) / x * (δ - hotspotThreshold x D₁ d₁ D₂ d₂) :=
      mul_pos hf (by linarith)
    linarith

/-- **Threshold theorem (hotspot of schedule 1 better).** For `x > 0`, `δ > 0` and
`D₂ d₂ < D₁ d₁`: the hotspot of schedule 1 has a strictly smaller BED than the hotspot of
schedule 2 iff `δ < x (D₂ - D₁) / (D₁ d₁ - D₂ d₂)`. -/
theorem hotspot_BED_lt_iff_lt_threshold {x δ D₁ d₁ D₂ d₂ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hP : D₂ * d₂ < D₁ * d₁) :
    BED x (δ * D₁) (δ * d₁) < BED x (δ * D₂) (δ * d₂) ↔
      δ < hotspotThreshold x D₁ d₁ D₂ d₂ := by
  have hP' : 0 < D₁ * d₁ - D₂ * d₂ := sub_pos.mpr hP
  have e := hotspot_BED_sub_threshold hx hP'.ne' δ
  have hf : 0 < δ * (D₁ * d₁ - D₂ * d₂) / x := by positivity
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have : 0 ≤ δ * (D₁ * d₁ - D₂ * d₂) / x * (δ - hotspotThreshold x D₁ d₁ D₂ d₂) :=
      mul_nonneg hf.le (by linarith)
    linarith
  · intro h
    have : δ * (D₁ * d₁ - D₂ * d₂) / x * (δ - hotspotThreshold x D₁ d₁ D₂ d₂) < 0 :=
      mul_neg_of_pos_of_neg hf (by linarith)
    linarith

/-- **Threshold theorem (equal hotspots).** For `x > 0`, `δ > 0` and `D₂ d₂ < D₁ d₁`: the
hotspots of the two schedules have the same BED iff `δ = x (D₂ - D₁) / (D₁ d₁ - D₂ d₂)`. -/
theorem hotspot_BED_eq_iff_threshold {x δ D₁ d₁ D₂ d₂ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hP : D₂ * d₂ < D₁ * d₁) :
    BED x (δ * D₁) (δ * d₁) = BED x (δ * D₂) (δ * d₂) ↔
      δ = hotspotThreshold x D₁ d₁ D₂ d₂ := by
  have hP' : 0 < D₁ * d₁ - D₂ * d₂ := sub_pos.mpr hP
  have e := hotspot_BED_sub_threshold hx hP'.ne' δ
  have hf : 0 < δ * (D₁ * d₁ - D₂ * d₂) / x := by positivity
  constructor
  · intro h
    rw [h, sub_self] at e
    rcases mul_eq_zero.mp e.symm with h0 | h0
    · exact absurd h0 hf.ne'
    · linarith
  · intro h
    rw [h, sub_self, mul_zero] at e
    rw [h]
    linarith

/-- **Meaning of the threshold at `δ = 1`.** For `x > 0` and `D₂ d₂ < D₁ d₁`, the threshold
exceeds 1 iff schedule 1 has a strictly smaller nominal BED than schedule 2 (then, for
`0 < δ < t`, which includes cold spots `δ < 1`, the nominal dose `δ = 1` and hotspots `1 < δ < t`, schedule 1 gives the
smaller BED, and for `δ > t` schedule 2 does). -/
theorem one_lt_hotspotThreshold_iff {x D₁ d₁ D₂ d₂ : ℝ} (hx : 0 < x)
    (hP : D₂ * d₂ < D₁ * d₁) :
    1 < hotspotThreshold x D₁ d₁ D₂ d₂ ↔ BED x D₁ d₁ < BED x D₂ d₂ := by
  have h := hotspot_BED_lt_iff_lt_threshold (δ := 1) hx one_pos hP
  simp only [one_mul] at h
  exact h.symm

/-- **Threshold theorem for EQD2.** For `x > 0`, `δ > 0` and `D₂ d₂ < D₁ d₁`: the hotspot of
schedule 1 has a strictly larger EQD2 than the hotspot of schedule 2 iff
`x (D₂ - D₁) / (D₁ d₁ - D₂ d₂) < δ`. -/
theorem hotspot_EQD2_lt_iff_threshold_lt {x δ D₁ d₁ D₂ d₂ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hP : D₂ * d₂ < D₁ * d₁) :
    EQD2 x (δ * D₂) (δ * d₂) < EQD2 x (δ * D₁) (δ * d₁) ↔
      hotspotThreshold x D₁ d₁ D₂ d₂ < δ := by
  rw [← not_le, ← BED_le_iff_EQD2_le hx, not_le]
  exact hotspot_BED_lt_iff_threshold_lt hx hδ hP

/-- **Equal hotspots, EQD2.** For `x > 0`, `δ > 0` and `D₂ d₂ < D₁ d₁`: the hotspots of the two
schedules have the same EQD2 iff `δ = x (D₂ - D₁) / (D₁ d₁ - D₂ d₂)`. -/
theorem hotspot_EQD2_eq_iff_threshold {x δ D₁ d₁ D₂ d₂ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hP : D₂ * d₂ < D₁ * d₁) :
    EQD2 x (δ * D₁) (δ * d₁) = EQD2 x (δ * D₂) (δ * d₂) ↔
      δ = hotspotThreshold x D₁ d₁ D₂ d₂ := by
  rw [← BED_eq_iff_EQD2_eq hx]
  exact hotspot_BED_eq_iff_threshold hx hδ hP

end LQ
