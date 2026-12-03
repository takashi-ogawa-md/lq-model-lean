import LQ.Cumulative

/-!
# Summing physical doses before converting to EQD2

**Formulation.** Course `i` (`i ∈ s`) is given in `n i` fractions of `d i` Gy (all courses with
the same α/β ratio `x`), so its physical
dose is `n i · d i`. Two ways of summing the courses are compared:

* *convert first* (the LQ-model value when the BEDs of the courses are simply added, with no
  recovery or time factor): convert each course to EQD2 and add,
  `totalEQD2 x s (n · d) d = Σ EQD2 x (n i d i) (d i)`;
* *sum first*: add the physical doses `D = Σ n i d i` and the numbers of fractions
  `N = Σ n i`, treat the sum as one course of `N` equal fractions of `D / N` Gy (the total dose
  divided by the total number of fractions), and convert that to EQD2: `EQD2 x D (D / N)`.

For `x > 0`, `n i ≥ 0` and `N = Σ n i > 0`, summing first never gives more than converting
first, and the gap is

`(Σ n i (d i - m)²) / (2 + x)`, with `m = D / N` the fraction-weighted mean dose per fraction,

so the two agree exactly when every course with `n i > 0` has the same dose per fraction `m`
(a course with `n i = 0` contributes nothing, whatever its `d i`). For two courses
given as total dose `D₁, D₂` in fractions of `d₁, d₂` Gy (so `D₁/d₁` and `D₂/d₂` fractions), the
gap is `D₁ D₂ (d₁ - d₂)² / ((D₁ d₂ + D₂ d₁)(2 + x))`.

The number of fractions `n i` is a real number here (only `n i ≥ 0` and `Σ n i > 0` are used;
the gap identity itself needs only `Σ n i ≠ 0`).
-/

namespace LQ

open Finset

variable {ι : Type*}

/-- **Gap between converting first and summing first.** For `x > 0` and courses with `n i`
fractions of `d i` Gy (with `N = Σ n i ≠ 0`):

`Σ EQD2(n i d i, d i) - EQD2(Σ n i d i, (Σ n i d i)/N) = (Σ n i (d i - m)²) / (2 + x)`,

where `m = (Σ n i d i) / N` is the fraction-weighted mean dose per fraction. -/
theorem totalEQD2_sub_EQD2_sum {x : ℝ} (hx : 0 < x) (s : Finset ι) (n d : ι → ℝ)
    (hN : ∑ i ∈ s, n i ≠ 0) :
    totalEQD2 x s (fun i => n i * d i) d -
        EQD2 x (∑ i ∈ s, n i * d i) ((∑ i ∈ s, n i * d i) / ∑ i ∈ s, n i) =
      (∑ i ∈ s, n i * (d i - (∑ j ∈ s, n j * d j) / ∑ j ∈ s, n j) ^ 2) / (2 + x) := by
  have h2 : 2 + x ≠ 0 := by positivity
  rw [sum_mul_sq_sub_wmean s n d hN, totalEQD2_eq hx, EQD2_eq hx]
  have e : ∑ i ∈ s, n i * d i * (d i + x) =
      ∑ i ∈ s, n i * d i ^ 2 + x * ∑ i ∈ s, n i * d i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e]
  field_simp
  ring

/-- **Summing first never gives more.** For `x > 0`, `n i ≥ 0` and `Σ n i > 0`: the EQD2 of the
summed physical dose, treated as equal fractions of (total dose)/(total number of fractions), is
at most the sum of the EQD2 of each course. -/
theorem EQD2_sum_le_totalEQD2 {x : ℝ} (hx : 0 < x) {s : Finset ι} {n : ι → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ n i) (hN : 0 < ∑ i ∈ s, n i) (d : ι → ℝ) :
    EQD2 x (∑ i ∈ s, n i * d i) ((∑ i ∈ s, n i * d i) / ∑ i ∈ s, n i) ≤
      totalEQD2 x s (fun i => n i * d i) d := by
  have h := totalEQD2_sub_EQD2_sum hx s n d hN.ne'
  have : 0 ≤ (∑ i ∈ s, n i * (d i - (∑ j ∈ s, n j * d j) / ∑ j ∈ s, n j) ^ 2) / (2 + x) :=
    div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hn i hi) (sq_nonneg _))
      (by positivity)
  linarith

/-- **Equality case.** For `x > 0`, `n i ≥ 0` and `Σ n i > 0`: summing first gives the same
EQD2 as converting first iff every course that is actually given (`n i > 0`) has the
fraction-weighted mean dose per fraction. -/
theorem EQD2_sum_eq_totalEQD2_iff {x : ℝ} (hx : 0 < x) {s : Finset ι} {n : ι → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ n i) (hN : 0 < ∑ i ∈ s, n i) (d : ι → ℝ) :
    EQD2 x (∑ i ∈ s, n i * d i) ((∑ i ∈ s, n i * d i) / ∑ i ∈ s, n i) =
        totalEQD2 x s (fun i => n i * d i) d ↔
      ∀ i ∈ s, 0 < n i → d i = (∑ j ∈ s, n j * d j) / ∑ j ∈ s, n j := by
  have h2 : (2 : ℝ) + x ≠ 0 := by positivity
  rw [eq_comm, ← sub_eq_zero, totalEQD2_sub_EQD2_sum hx s n d hN.ne', div_eq_zero_iff,
    or_iff_left h2,
    Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hn i hi) (sq_nonneg _))]
  apply forall₂_congr
  intro i hi
  constructor
  · intro h hpos
    have h0 := (mul_eq_zero.mp h).resolve_left hpos.ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
  · intro h
    rcases (hn i hi).lt_or_eq with hpos | h0
    · rw [← h hpos, sub_self]; ring
    · rw [← h0]; ring

/-- **Two courses: the gap.** Course 1: total dose `D₁` in fractions of `d₁` Gy (`D₁/d₁`
fractions); course 2: `D₂` in fractions of `d₂` Gy. With `x, D₁, D₂, d₁, d₂ > 0`, summing first
(`D₁ + D₂` in `D₁/d₁ + D₂/d₂` equal fractions) falls short of converting first by

`D₁ D₂ (d₁ - d₂)² / ((D₁ d₂ + D₂ d₁)(2 + x))`. -/
theorem EQD2_add_sub_lumped {x D₁ D₂ d₁ d₂ : ℝ} (hx : 0 < x) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    EQD2 x D₁ d₁ + EQD2 x D₂ d₂ - EQD2 x (D₁ + D₂) ((D₁ + D₂) / (D₁ / d₁ + D₂ / d₂)) =
      D₁ * D₂ * (d₁ - d₂) ^ 2 / ((D₁ * d₂ + D₂ * d₁) * (2 + x)) := by
  have h1 : 0 < D₁ * d₂ + D₂ * d₁ := by positivity
  have h2 : 0 < D₁ / d₁ + D₂ / d₂ := by positivity
  have h3 : 2 + x ≠ 0 := by positivity
  rw [EQD2_eq hx, EQD2_eq hx, EQD2_eq hx]
  field_simp
  ring

/-- **Two courses: summing first never gives more.** With `x, D₁, D₂, d₁, d₂ > 0`, the EQD2 of
`D₁ + D₂` in `D₁/d₁ + D₂/d₂` equal fractions is at most `EQD2(D₁, d₁) + EQD2(D₂, d₂)`. -/
theorem EQD2_lumped_le_add {x D₁ D₂ d₁ d₂ : ℝ} (hx : 0 < x) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    EQD2 x (D₁ + D₂) ((D₁ + D₂) / (D₁ / d₁ + D₂ / d₂)) ≤ EQD2 x D₁ d₁ + EQD2 x D₂ d₂ := by
  have e := EQD2_add_sub_lumped hx hD₁ hD₂ hd₁ hd₂
  have : 0 ≤ D₁ * D₂ * (d₁ - d₂) ^ 2 / ((D₁ * d₂ + D₂ * d₁) * (2 + x)) := by positivity
  linarith

/-- **Two courses: equality case.** With `x, D₁, D₂, d₁, d₂ > 0`, summing first gives the same
EQD2 as converting first iff the two courses have the same dose per fraction. -/
theorem EQD2_lumped_eq_add_iff {x D₁ D₂ d₁ d₂ : ℝ} (hx : 0 < x) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    EQD2 x (D₁ + D₂) ((D₁ + D₂) / (D₁ / d₁ + D₂ / d₂)) = EQD2 x D₁ d₁ + EQD2 x D₂ d₂ ↔
      d₁ = d₂ := by
  have e := EQD2_add_sub_lumped hx hD₁ hD₂ hd₁ hd₂
  have hden : 0 < (D₁ * d₂ + D₂ * d₁) * (2 + x) := by positivity
  constructor
  · intro h
    rw [← h, sub_self] at e
    have h0 : D₁ * D₂ * (d₁ - d₂) ^ 2 = 0 := by
      have e' := e.symm
      rwa [div_eq_zero_iff, or_iff_left hden.ne'] at e'
    have hsq : (d₁ - d₂) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity)
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)
  · rintro rfl
    rw [sub_self, sq, mul_zero, mul_zero, zero_div] at e
    linarith

end LQ
