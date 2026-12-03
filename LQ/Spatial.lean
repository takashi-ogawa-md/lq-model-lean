import LQ.Cumulative

/-!
# Dose heterogeneity across voxels

**Formulation.** An organ (or target) is divided into voxels `j ∈ s` with volume weights
`w j ≥ 0`, `Σ w j = 1`. Voxel `j` receives the total dose `D j` in the same number `n > 0` of
fractions (all voxels with the same α/β ratio `x`), and it receives the same dose in every fraction, so its dose per fraction is
`D j / n`. (This is an assumption: the same total dose in the same number of unequal fractions,
for example 1 + 3 Gy instead of 2 + 2 Gy, gives a different BED; see `fracBED` in
`Cumulative.lean`.) Two quantities are compared:

* the EQD2 of the mean dose, `EQD2(D̄, D̄/n)` with `D̄ = Σ w j D j`;
* the mean of the voxel EQD2 values, `Σ w j EQD2(D j, D j / n)`.

The EQD2 of the mean dose is never larger, and the gap is

`(Σ w j (D j - D̄)²) / (n (2 + x))` = (weighted dose variance) / (n (2 + x)),

so the two agree exactly when the dose is uniform on the voxels with positive weight. The
number of fractions `n` is a real number here (only `n > 0` is used).
-/

namespace LQ

open Finset

variable {ι : Type*}

/-- **The gap.** For `x > 0`, `n > 0` and weights with `Σ w j = 1`:

`Σ w j EQD2(D j, D j/n) - EQD2(D̄, D̄/n) = (Σ w j (D j - D̄)²) / (n (2 + x))`,

with `D̄ = Σ w j D j` the mean dose. -/
theorem spatial_EQD2_sub {x n : ℝ} (hx : 0 < x) (hn : 0 < n) (s : Finset ι) (w D : ι → ℝ)
    (hw1 : ∑ j ∈ s, w j = 1) :
    ∑ j ∈ s, w j * EQD2 x (D j) (D j / n) -
        EQD2 x (∑ j ∈ s, w j * D j) ((∑ j ∈ s, w j * D j) / n) =
      (∑ j ∈ s, w j * (D j - ∑ k ∈ s, w k * D k) ^ 2) / (n * (2 + x)) := by
  have h2 : 2 + x ≠ 0 := by positivity
  have hn' : n ≠ 0 := hn.ne'
  have h := sum_mul_sq_sub_wmean s w D (by rw [hw1]; exact one_ne_zero)
  simp only [hw1, div_one] at h
  have e : ∑ j ∈ s, w j * EQD2 x (D j) (D j / n) =
      ((∑ j ∈ s, w j * D j ^ 2) / n + x * ∑ j ∈ s, w j * D j) / (2 + x) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EQD2_eq hx]
    field_simp
  rw [h, e, EQD2_eq hx]
  field_simp
  ring

/-- **The EQD2 of the mean dose is never larger.** For `x > 0`, `n > 0`, weights `w j ≥ 0` with
`Σ w j = 1`: `EQD2(D̄, D̄/n) ≤ Σ w j EQD2(D j, D j/n)`. -/
theorem EQD2_mean_dose_le {x n : ℝ} (hx : 0 < x) (hn : 0 < n) {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ j ∈ s, 0 ≤ w j) (hw1 : ∑ j ∈ s, w j = 1) (D : ι → ℝ) :
    EQD2 x (∑ j ∈ s, w j * D j) ((∑ j ∈ s, w j * D j) / n) ≤
      ∑ j ∈ s, w j * EQD2 x (D j) (D j / n) := by
  have h := spatial_EQD2_sub hx hn s w D hw1
  have : 0 ≤ (∑ j ∈ s, w j * (D j - ∑ k ∈ s, w k * D k) ^ 2) / (n * (2 + x)) :=
    div_nonneg (Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))
      (by positivity)
  linarith

/-- **Equality case.** For `x > 0`, `n > 0`, weights `w j ≥ 0` with `Σ w j = 1`: the EQD2 of
the mean dose equals the mean voxel EQD2 iff every voxel with positive weight receives the mean
dose (the dose is uniform where the weight is positive). -/
theorem EQD2_mean_dose_eq_iff {x n : ℝ} (hx : 0 < x) (hn : 0 < n) {s : Finset ι}
    {w : ι → ℝ} (hw : ∀ j ∈ s, 0 ≤ w j) (hw1 : ∑ j ∈ s, w j = 1) (D : ι → ℝ) :
    EQD2 x (∑ j ∈ s, w j * D j) ((∑ j ∈ s, w j * D j) / n) =
        ∑ j ∈ s, w j * EQD2 x (D j) (D j / n) ↔
      ∀ j ∈ s, 0 < w j → D j = ∑ k ∈ s, w k * D k := by
  have hden : n * (2 + x) ≠ 0 := by positivity
  rw [eq_comm, ← sub_eq_zero, spatial_EQD2_sub hx hn s w D hw1, div_eq_zero_iff,
    or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))]
  apply forall₂_congr
  intro j hj
  constructor
  · intro h hpos
    have h0 := (mul_eq_zero.mp h).resolve_left hpos.ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
  · intro h
    rcases (hw j hj).lt_or_eq with hpos | h0
    · rw [← h hpos, sub_self]; ring
    · rw [← h0]; ring

end LQ
