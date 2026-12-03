import LQ.Basic
import LQ.Conversion
import LQ.AlphaBeta
import LQ.Cumulative
import LQ.FixedFractions
import LQ.TherapeuticRatio
import LQ.Summation
import LQ.Spatial
import LQ.Hotspot
import LQ.AlphaBetaFit

/-!
# Worked examples and non-vacuity witnesses

Numerical examples checked by Lean, and examples showing, for some of the main theorems, that
their hypotheses can be met by concrete values (so those theorems are not vacuous). The proofs
below use 24 of the 138 main theorems; the others are not individually applied here. The
numbers are illustrative values chosen for easy arithmetic, not treatment recommendations.
-/

namespace LQ.Witnesses

open LQ

/-- 60 Gy in 20 fractions (3 Gy) with α/β = 2: EQD2 = 75 Gy. -/
theorem eqd2_60_3_ab2 : EQD2 2 60 3 = 75 := by
  rw [EQD2_eq (by norm_num)]; norm_num

/-- 60 Gy in 20 fractions (3 Gy) with α/β = 3: EQD2 = 72 Gy. -/
theorem eqd2_60_3_ab3 : EQD2 3 60 3 = 72 := by
  rw [EQD2_eq (by norm_num)]; norm_num

/-- 60 Gy in 20 fractions (3 Gy) with α/β = 10: EQD2 = 65 Gy. -/
theorem eqd2_60_3_ab10 : EQD2 10 60 3 = 65 := by
  rw [EQD2_eq (by norm_num)]; norm_num

/-- 60 Gy in 3-Gy fractions with α/β = 3: BED = 120 Gy. -/
theorem bed_60_3_ab3 : BED 3 60 3 = 120 := by
  unfold BED; norm_num

/-- 50 Gy in 2-Gy fractions: EQD2 = 50 Gy for α/β = 3 (and for every positive α/β). -/
theorem eqd2_50_2_ab3 : EQD2 3 50 2 = 50 := EQD2_two (by norm_num) 50

/-- 36.25 Gy in 5 fractions (7.25 Gy) with α/β = 1.5: EQD2 = 90.625 Gy. -/
theorem eqd2_sbrt_prostate : EQD2 (3 / 2) (145 / 4) (29 / 4) = 725 / 8 := by
  rw [EQD2_eq (by norm_num)]; norm_num

/-- Conversion example: 60 Gy in 3-Gy fractions ≙ 75 Gy in 2-Gy fractions (α/β = 2), and back. -/
theorem convert_example : convert 2 3 2 60 = 75 ∧ convert 2 2 3 75 = 60 := by
  constructor <;> norm_num [convert]

/-- `isoD` example: BED 120 Gy (α/β = 3) with 3-Gy fractions needs 60 Gy. -/
theorem isoD_example : isoD 3 120 3 = 60 := by
  norm_num [isoD]

/-- The 3-Gy schedule is in the "falling" case: 2 < 3, so the main theorem applies. -/
theorem strictAnti_example : StrictAntiOn (fun x => EQD2 x 60 3) (Set.Ioi 0) :=
  (EQD2_strictAntiOn_iff (by norm_num)).mpr (by norm_num)

/-- 1.8-Gy fractions are in the "rising" case. -/
theorem strictMono_example : StrictMonoOn (fun x => EQD2 x 50.4 1.8) (Set.Ioi 0) :=
  (EQD2_strictMonoOn_iff (by norm_num)).mpr (by norm_num)

/-- End-point example: 60 Gy/20 fractions meets "EQD2 ≤ 75" for every α/β in `[2, 10]`,
because it meets it at α/β = 2. -/
theorem endpoint_example : ∀ x ∈ Set.Icc (2 : ℝ) 10, EQD2 x 60 3 ≤ 75 :=
  (forall_Icc_EQD2_le_iff_of_two_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (le_of_eq eqd2_60_3_ab2)

/-- The constraint "EQD2 ≤ 72" fails for some α/β in `[2, 10]` (namely α/β = 2). -/
theorem endpoint_counterexample : ¬ ∀ x ∈ Set.Icc (2 : ℝ) 10, EQD2 x 60 3 ≤ 72 := by
  intro h
  have := h 2 ⟨le_rfl, by norm_num⟩
  rw [eqd2_60_3_ab2] at this
  norm_num at this

/-- Bounds example: 60 Gy in 3-Gy fractions has `60 < EQD2 < 90` for every α/β `> 0`. -/
theorem bounds_example (x : ℝ) (hx : 0 < x) : 60 < EQD2 x 60 3 ∧ EQD2 x 60 3 < 90 := by
  have h := EQD2_bounds_of_two_lt hx (show (0 : ℝ) < 60 by norm_num) (show (2 : ℝ) < 3 by norm_num)
  norm_num at h
  exact h

/-- Two courses: 30 Gy/10 fractions (3 Gy) and 30 Gy/15 fractions (2 Gy). Direction factor
`S = 30·(2-3) + 30·(2-2) = -30 < 0`. -/
theorem dirFactor_example :
    dirFactor (Finset.univ : Finset (Fin 2)) ![30, 30] ![3, 2] = -30 := by
  simp [dirFactor, Fin.sum_univ_two]; norm_num

/-- A course with 1.8-Gy fractions and one with 2.5-Gy fractions whose contributions to the
α/β dependence cancel: `S = 0`, so the summed EQD2 does not depend on α/β (> 0)
(45·0.2 = 18·0.5). -/
theorem dirFactor_zero_example :
    dirFactor (Finset.univ : Finset (Fin 2)) ![45, 18] ![1.8, 2.5] = 0 := by
  simp [dirFactor, Fin.sum_univ_two]; norm_num

/-- Uneven fractions: 4 Gy + 2 Gy has a larger BED (α/β = 3) than 3 Gy + 3 Gy
(`6 + 20/3 > 6 + 18/3`). -/
theorem uneven_example :
    fracBED 3 (Finset.univ : Finset (Fin 2)) ![3, 3] <
      fracBED 3 (Finset.univ : Finset (Fin 2)) ![4, 2] := by
  simp [fracBED, Fin.sum_univ_two]; norm_num

/-- Iso-effect for every α/β > 0: fractions (1, 4, 4) and (3, 3, 3) have the same total (9 Gy)
but different sums of squares (33 vs 27), so they are not iso-effective for every α/β > 0. -/
theorem not_isoeffect_example :
    ¬ ∀ x : ℝ, 0 < x → fracBED x (Finset.univ : Finset (Fin 3)) ![1, 4, 4] =
        fracBED x (Finset.univ : Finset (Fin 3)) ![3, 3, 3] := by
  rw [fracBED_eq_forall_iff]
  simp [Fin.sum_univ_three]
  norm_num

/-- Fractions (0, 3, 3) and (1, 1, 4) have the same total (6 Gy) and the same sum of squares
(18 Gy²), so they are iso-effective for every α/β > 0. -/
theorem isoeffect_example :
    ∀ x : ℝ, 0 < x → fracBED x (Finset.univ : Finset (Fin 3)) ![0, 3, 3] =
        fracBED x (Finset.univ : Finset (Fin 3)) ![1, 1, 4] := by
  rw [fracBED_eq_forall_iff]
  simp [Fin.sum_univ_three]
  norm_num

/-- Recovery (theorem applied): a larger recovery factor leaves a strictly larger allowance
(previous EQD2 60 Gy, limit 100 Gy: 30 % recovery leaves 58 Gy, 50 % leaves 70 Gy). -/
theorem remaining_example :
    (100 : ℝ) - (1 - 0.3) * 60 < 100 - (1 - 0.5) * 60 ∧ (100 : ℝ) - (1 - 0.5) * 60 = 70 :=
  ⟨remaining_strictMono (L := 100) (show (0 : ℝ) < 60 by norm_num) (by norm_num), by norm_num⟩

/-- Re-irradiation (theorem applied): a previous 60 Gy in 3-Gy fractions with 50 % recovery
plus a new 30 Gy in 3-Gy fractions stays at or below 75 Gy (recovery-adjusted summed EQD2) for every
α/β in `[2, 10]`, because it does at α/β = 2 (37.5 + 37.5 = 75). -/
theorem reirradiation_example :
    ∀ x ∈ Set.Icc (2 : ℝ) 10,
      ∑ i : Fin 2, (1 - ![0.5, 0] i) * EQD2 x (![60, 30] i) (![3, 3] i) ≤ 75 := by
  intro x hx
  rw [recovered_eq_totalEQD2]
  revert x
  rw [forall_Icc_totalEQD2_le_iff_of_nonpos
    (dirFactor_recovered_nonpos (by intro i _; fin_cases i <;> norm_num)
      (by intro i _; fin_cases i <;> norm_num) (by intro i _; fin_cases i <;> norm_num))
    (by norm_num) (by norm_num)]
  rw [totalEQD2_eq (by norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

/-- Fixed number of fractions, exact: EQD2 limit 40 Gy in 5 fractions with α/β = 3 allows
exactly 5 Gy per fraction (25 Gy total; 25·8/5 = 40). -/
theorem allowedD_exact_example : allowedD 3 5 40 = 5 :=
  (allowedD_unique (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [EQD2_eq (by norm_num)]; norm_num)).symm

/-- EQD2 limit 50 Gy converted to 5 fractions with α/β = 2: total dose between 27.0 and
27.1 Gy (exactly 5(√41 − 1) ≈ 27.02 Gy). -/
theorem allowedTotal_50_5_ab2 :
    27 ≤ 5 * allowedD 2 5 50 ∧ 5 * allowedD 2 5 50 < 27.1 := by
  have h1 : (5.4 : ℝ) ≤ allowedD 2 5 50 := by
    rw [le_allowedD_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      EQD2_eq (by norm_num)]
    norm_num
  have h2 : allowedD 2 5 50 < 5.42 := by
    rw [allowedD_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      EQD2_eq (by norm_num)]
    norm_num
  constructor <;> linarith

/-- The same with α/β = 3: total dose between 28.6 and 28.65 Gy (≈ 28.64 Gy). -/
theorem allowedTotal_50_5_ab3 :
    28.6 ≤ 5 * allowedD 3 5 50 ∧ 5 * allowedD 3 5 50 < 28.65 := by
  have h1 : (5.72 : ℝ) ≤ allowedD 3 5 50 := by
    rw [le_allowedD_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      EQD2_eq (by norm_num)]
    norm_num
  have h2 : allowedD 3 5 50 < 5.73 := by
    rw [allowedD_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      EQD2_eq (by norm_num)]
    norm_num
  constructor <;> linarith

/-- `L = 50 > 2n = 10`, so the lower α/β is the safe side: α/β = 2 allows strictly less than
α/β = 3 (theorem applied). -/
theorem allowedD_safe_side_example : allowedD 2 5 50 < allowedD 3 5 50 :=
  allowedD_strictMonoOn (n := 5) (L := 50) (by norm_num) (by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)

/-- End-point version: 5.4 Gy × 5 meets the 50 Gy EQD2 limit for every α/β in `[2, 10]`. -/
theorem allowedD_endpoint_example : ∀ x ∈ Set.Icc (2 : ℝ) 10, 5.4 ≤ allowedD x 5 50 :=
  (forall_Icc_le_allowedD_iff_of_two_n_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by
      rw [le_allowedD_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        EQD2_eq (by norm_num)]
      norm_num)

/-- `L = 2n`: EQD2 limit 10 Gy in 5 fractions allows exactly 2 Gy for every positive α/β. -/
theorem allowedD_two_example (x : ℝ) (hx : 0 < x) : allowedD x 5 10 = 2 :=
  (allowedD_eq_two_iff hx (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Prostate-type case: tumour α/β 1.5, organ α/β 3, organ receives the full dose (δ = 1):
hypofractionation lowers the organ BED (1 < 3/1.5). -/
theorem hypofractionation_prostate_example :
    StrictAntiOn (fun d => oarBED 1.5 3 1 120 d) (Set.Ici 0) :=
  (hypofractionation_favourable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num)

/-- Tumour α/β 10, organ α/β 3, δ = 1: hypofractionation raises the organ BED (10 > 3). -/
theorem hypofractionation_unfavourable_example :
    StrictMonoOn (fun d => oarBED 10 3 1 72 d) (Set.Ici 0) :=
  (oarBED_strictMonoOn_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num)

/-- Tumour α/β 10, organ α/β 3, but the organ receives only 20 % of the dose: hypofractionation
is favourable again (0.2 < 3/10). -/
theorem hypofractionation_partial_dose_example :
    StrictAntiOn (fun d => oarBED 10 3 0.2 72 d) (Set.Ici 0) :=
  (hypofractionation_favourable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num)

/-! ## Uneven fractions, α/β uncertainty, summing doses, dose heterogeneity -/

/-- Uneven fractions: 60 Gy in 30 fractions given as 15 fractions of 2.2 Gy and 15 of 1.8 Gy,
with α/β = 3: the BED is 100.4 Gy, 0.4 Gy above 30 equal fractions of 2 Gy (BED 100 Gy); this is
`30 × 0.2² / 3` (consistent with `fracBED_sub_BED_mean`; computed directly here). -/
theorem fracBED_uneven_60_30_example :
    fracBED 3 Finset.univ (fun p : Fin 2 × Fin 15 => ![11 / 5, 9 / 5] p.1) - BED 3 60 2 =
      2 / 5 := by
  rw [fracBED_eq]
  simp [Fintype.sum_prod_type, BED]
  norm_num

/-- α/β uncertainty: 60 Gy in 3-Gy fractions with α/β equally likely to be 2 or 10 (mean 6): the
EQD2 at the mean α/β is 67.5 Gy, below the mean EQD2 (75 + 65)/2 = 70 Gy
(consistent with `EQD2_at_mean_le_mean_EQD2`). -/
theorem EQD2_jensen_example :
    EQD2 6 60 3 = 135 / 2 ∧ (EQD2 2 60 3 + EQD2 10 60 3) / 2 = 70 := by
  simp only [EQD2_eq (show (0 : ℝ) < 6 by norm_num), EQD2_eq (show (0 : ℝ) < 2 by norm_num),
    EQD2_eq (show (0 : ℝ) < 10 by norm_num)]
  norm_num

/-- Summing doses: 60 Gy in 30 fractions (2 Gy) plus 30 Gy in 10 fractions (3 Gy), α/β = 3. Converting
first gives 60 + 36 = 96 Gy; summing first (90 Gy in 40 fractions of 2.25 Gy) gives 94.5 Gy.
The gap 1.5 Gy is `60 × 30 × 1² / ((60 × 3 + 30 × 2) × 5)` (consistent with `EQD2_add_sub_lumped`). -/
theorem EQD2_sum_first_example :
    EQD2 3 60 2 + EQD2 3 30 3 = 96 ∧
      EQD2 3 (60 + 30) ((60 + 30) / (60 / 2 + 30 / 3)) = 189 / 2 := by
  simp only [EQD2_eq (show (0 : ℝ) < 3 by norm_num)]
  norm_num

/-- Dose heterogeneity: two voxels of equal volume receiving 70 Gy and 50 Gy in 25 fractions,
α/β = 3. The EQD2 of the mean dose (60 Gy in 2.4-Gy fractions) is 64.8 Gy; the mean voxel EQD2 is
(81.2 + 50)/2 = 65.6 Gy. The gap 0.8 Gy is `100 / (25 × 5)` (consistent with `spatial_EQD2_sub`). -/
theorem EQD2_spatial_example :
    EQD2 3 60 (60 / 25) = 324 / 5 ∧
      (EQD2 3 70 (70 / 25) + EQD2 3 50 (50 / 25)) / 2 = 328 / 5 := by
  simp only [EQD2_eq (show (0 : ℝ) < 3 by norm_num)]
  norm_num

/-! ## Hypofractionation and hotspots (example: breast schedules; the theorems are general, under their stated hypotheses) -/

/-- Non-vacuity of the threshold theorems: 26 Gy/5 fractions (5.2 Gy) against 40 Gy/15
fractions (8/3 Gy) meets `D₂ d₂ < D₁ d₁` (320/3 < 676/5), and α/β = 3 > 0. -/
theorem hotspot_breast_hypotheses : (0 : ℝ) < 3 ∧ (40 : ℝ) * (8 / 3) < 26 * (26 / 5) := by
  norm_num

/-- 26 Gy/5 fractions against 40 Gy/15 fractions with α/β = 3: the hotspot threshold is exactly
`3 · (40 - 26) / (676/5 - 320/3) = 315/214 ≈ 1.47`. -/
theorem hotspotThreshold_breast : hotspotThreshold 3 26 (26 / 5) 40 (8 / 3) = 315 / 214 := by
  norm_num [hotspotThreshold]

/-- A 107 % hotspot (theorem applied): below the threshold 315/214, so the hotspot of
26 Gy/5 fractions has a lower BED (α/β = 3) than the hotspot of 40 Gy/15 fractions. -/
theorem hotspot_breast_107 :
    BED 3 (1.07 * 26) (1.07 * (26 / 5)) < BED 3 (1.07 * 40) (1.07 * (8 / 3)) :=
  (hotspot_BED_lt_iff_lt_threshold (by norm_num) (by norm_num) hotspot_breast_hypotheses.2).mpr
    (by rw [hotspotThreshold_breast]; norm_num)

/-- A 150 % hotspot (theorem applied): above the threshold 315/214, so the hotspot of
26 Gy/5 fractions has a higher BED (α/β = 3) than the hotspot of 40 Gy/15 fractions. -/
theorem hotspot_breast_150 :
    BED 3 (3 / 2 * 40) (3 / 2 * (8 / 3)) < BED 3 (3 / 2 * 26) (3 / 2 * (26 / 5)) :=
  (hotspot_BED_lt_iff_threshold_lt (by norm_num) (by norm_num) hotspot_breast_hypotheses.2).mpr
    (by rw [hotspotThreshold_breast]; norm_num)

/-- Back-calculating α/β: if 78 Gy in 2-Gy fractions and 60 Gy in 3-Gy fractions are taken as
iso-effective, the LQ value is α/β = (180 - 156)/18 = 4/3 Gy; taking the first total dose as
77 Gy instead of 78 Gy (an error of 1 Gy in the iso-effective dose) changes it to 26/17 ≈ 1.53 Gy.
Arithmetic only. -/
theorem alphaBetaFit_78_60 : alphaBetaFit 78 2 60 3 = 4 / 3 ∧ alphaBetaFit 77 2 60 3 = 26 / 17 := by
  constructor <;> norm_num [alphaBetaFit]

/-- (Theorem applied.) With α/β = 4/3 the two schedules have the same BED (195 Gy). -/
theorem isoeffect_78_60 : BED (4 / 3) 78 2 = BED (4 / 3) 60 3 :=
  (BED_eq_iff_alphaBetaFit (by norm_num) (by norm_num) 2 3).mpr alphaBetaFit_78_60.1.symm

end LQ.Witnesses
