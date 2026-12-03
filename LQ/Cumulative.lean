import LQ.AlphaBeta

/-!
# Several courses or uneven fractions

**Summed EQD2 of several courses.** Courses `i ∈ s` with total dose `D i` and dose per fraction
`d i` (all for the same α/β ratio `x`) give the summed EQD2
`totalEQD2 x s D d = Σ EQD2 x (D i) (d i) = (Σ D i (d i + x)) / (2 + x)`.
It is always monotone in `x > 0`; the direction is decided only by the sign of
`S = Σ D i (2 - d i)`, i.e. (when `Σ D i > 0`) by whether the dose-weighted mean dose per
fraction `(Σ D i d i) / (Σ D i)` is above or below 2 Gy. So the end-point theorems of `AlphaBeta.lean`
carry over to summed (re-irradiation) doses.

**Recovery factor.** In re-irradiation, a fraction `r i ∈ [0, 1]` of course `i` is often
assumed to have been recovered; the recovery-adjusted (residual) summed dose
`Σ (1 - r i) EQD2 i` is again a summed EQD2 (with total doses `(1 - r i) D i`). The factors
`r i` are fixed numbers that do not change with α/β; under this assumption the
direction in α/β is decided by the sign of `Σ (1 - r i) D i (2 - d i)`.

**Uneven fractions.** With fraction doses `d i` (`i ∈ s`), the BED is
`Σ d i (1 + d i / x) = Σ d i + (Σ d i²) / x`. For the same total dose and the same number of
fractions, equal fractions give the smallest BED; two fraction patterns are iso-effective for
every α/β > 0 iff they have the same total dose and the same sum of squared fraction doses.
The exact gap is `fracBED - BED(mean) = Σ (d i - m)² / x` (number of fractions × variance of the
fraction doses / α/β), zero iff all fractions are equal.
-/

namespace LQ

open Finset

variable {ι : Type*}

/-- Summed EQD2 of the courses `i ∈ s`. -/
noncomputable def totalEQD2 (x : ℝ) (s : Finset ι) (D d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, EQD2 x (D i) (d i)

/-- The direction factor `S = Σ D i (2 - d i)`. -/
def dirFactor (s : Finset ι) (D d : ι → ℝ) : ℝ := ∑ i ∈ s, D i * (2 - d i)

/-- `totalEQD2 = (Σ D i (d i + x)) / (2 + x)` for `x > 0`. -/
theorem totalEQD2_eq {x : ℝ} (hx : 0 < x) (s : Finset ι) (D d : ι → ℝ) :
    totalEQD2 x s D d = (∑ i ∈ s, D i * (d i + x)) / (2 + x) := by
  unfold totalEQD2
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => EQD2_eq hx (D i) (d i))

/-- `S = 2 Σ D i - Σ D i d i`. -/
theorem dirFactor_eq (s : Finset ι) (D d : ι → ℝ) :
    dirFactor s D d = 2 * ∑ i ∈ s, D i - ∑ i ∈ s, D i * d i := by
  unfold dirFactor
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- `S < 0` iff `Σ D i d i > 2 Σ D i` (for `Σ D i > 0`: iff the dose-weighted mean dose per
fraction is above 2 Gy). -/
theorem dirFactor_neg_iff (s : Finset ι) (D d : ι → ℝ) :
    dirFactor s D d < 0 ↔ 2 * ∑ i ∈ s, D i < ∑ i ∈ s, D i * d i := by
  rw [dirFactor_eq]; constructor <;> intro h <;> linarith

/-- `S > 0` iff `Σ D i d i < 2 Σ D i` (for `Σ D i > 0`: iff the dose-weighted mean dose per
fraction is below 2 Gy). -/
theorem dirFactor_pos_iff (s : Finset ι) (D d : ι → ℝ) :
    0 < dirFactor s D d ↔ ∑ i ∈ s, D i * d i < 2 * ∑ i ∈ s, D i := by
  rw [dirFactor_eq]; constructor <;> intro h <;> linarith

/-- Key identity for the summed EQD2. -/
theorem totalEQD2_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : Finset ι) (D d : ι → ℝ) :
    totalEQD2 y s D d - totalEQD2 x s D d =
      dirFactor s D d * (y - x) / ((2 + x) * (2 + y)) := by
  unfold totalEQD2 dirFactor
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => EQD2_sub hx hy (D i) (d i))

/-- If `S ≤ 0` (for `Σ D i > 0`: weighted mean dose per fraction ≥ 2 Gy), the summed EQD2 does
not increase with α/β. -/
theorem totalEQD2_antitoneOn {s : Finset ι} {D d : ι → ℝ} (hS : dirFactor s D d ≤ 0) :
    AntitoneOn (fun x => totalEQD2 x s D d) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have e := totalEQD2_sub hx hy s D d
  have : dirFactor s D d * (y - x) / ((2 + x) * (2 + y)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hS (by linarith))
      (by positivity)
  show totalEQD2 y s D d ≤ totalEQD2 x s D d
  linarith

/-- If `S ≥ 0` (for `Σ D i > 0`: weighted mean dose per fraction ≤ 2 Gy), the summed EQD2 does
not decrease with α/β. -/
theorem totalEQD2_monotoneOn {s : Finset ι} {D d : ι → ℝ} (hS : 0 ≤ dirFactor s D d) :
    MonotoneOn (fun x => totalEQD2 x s D d) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have e := totalEQD2_sub hx hy s D d
  have : 0 ≤ dirFactor s D d * (y - x) / ((2 + x) * (2 + y)) :=
    div_nonneg (mul_nonneg hS (by linarith)) (by positivity)
  show totalEQD2 x s D d ≤ totalEQD2 y s D d
  linarith

/-- The summed EQD2 strictly decreases with α/β iff `S < 0`. -/
theorem totalEQD2_strictAntiOn_iff (s : Finset ι) (D d : ι → ℝ) :
    StrictAntiOn (fun x => totalEQD2 x s D d) (Set.Ioi 0) ↔ dirFactor s D d < 0 := by
  constructor
  · intro h
    have h12 := h (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    have e := totalEQD2_sub (x := 1) (y := 2) (by norm_num) (by norm_num) s D d
    simp only at h12
    by_contra hc
    rw [not_lt] at hc
    have : 0 ≤ dirFactor s D d * (2 - 1) / ((2 + 1) * (2 + 2)) :=
      div_nonneg (mul_nonneg hc (by norm_num)) (by norm_num)
    linarith
  · intro hS x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    have e := totalEQD2_sub hx hy s D d
    have : dirFactor s D d * (y - x) / ((2 + x) * (2 + y)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hS (by linarith)) (by positivity)
    show totalEQD2 y s D d < totalEQD2 x s D d
    linarith

/-- The summed EQD2 strictly increases with α/β iff `S > 0`. -/
theorem totalEQD2_strictMonoOn_iff (s : Finset ι) (D d : ι → ℝ) :
    StrictMonoOn (fun x => totalEQD2 x s D d) (Set.Ioi 0) ↔ 0 < dirFactor s D d := by
  constructor
  · intro h
    have h12 := h (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    have e := totalEQD2_sub (x := 1) (y := 2) (by norm_num) (by norm_num) s D d
    simp only at h12
    by_contra hc
    rw [not_lt] at hc
    have : dirFactor s D d * (2 - 1) / ((2 + 1) * (2 + 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by norm_num))
        (by norm_num)
    linarith
  · intro hS x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    have e := totalEQD2_sub hx hy s D d
    have : 0 < dirFactor s D d * (y - x) / ((2 + x) * (2 + y)) :=
      div_pos (mul_pos hS (by linarith)) (by positivity)
    show totalEQD2 x s D d < totalEQD2 y s D d
    linarith

/-- The summed EQD2 is the same for every positive α/β iff `S = 0`. -/
theorem totalEQD2_const_iff (s : Finset ι) (D d : ι → ℝ) :
    (∀ x y : ℝ, 0 < x → 0 < y → totalEQD2 x s D d = totalEQD2 y s D d) ↔
      dirFactor s D d = 0 := by
  constructor
  · intro h
    have e := totalEQD2_sub (x := 1) (y := 2) (by norm_num) (by norm_num) s D d
    rw [h 2 1 (by norm_num) (by norm_num), sub_self] at e
    have e' := e.symm
    field_simp at e'
    linarith
  · intro hS x y hx hy
    have e := totalEQD2_sub hx hy s D d
    rw [hS, zero_mul, zero_div] at e
    linarith

/-- **Organ at risk, summed dose, `S ≤ 0`.** For `0 < a ≤ b`: the constraint holds for every
α/β in `[a, b]` iff it holds at the smallest one, `a`. -/
theorem forall_Icc_totalEQD2_le_iff_of_nonpos {s : Finset ι} {D d : ι → ℝ} {a b L : ℝ}
    (hS : dirFactor s D d ≤ 0) (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, totalEQD2 x s D d ≤ L) ↔ totalEQD2 a s D d ≤ L := by
  constructor
  · intro h; exact h a ⟨le_rfl, hab⟩
  · intro h x hx
    exact le_trans (totalEQD2_antitoneOn hS (show a ∈ Set.Ioi 0 from ha)
      (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1) hx.1) h

/-- **Organ at risk, summed dose, `S ≥ 0`.** For `0 < a ≤ b`: the constraint holds for every
α/β in `[a, b]` iff it holds at the largest one, `b`. -/
theorem forall_Icc_totalEQD2_le_iff_of_nonneg {s : Finset ι} {D d : ι → ℝ} {a b L : ℝ}
    (hS : 0 ≤ dirFactor s D d) (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, totalEQD2 x s D d ≤ L) ↔ totalEQD2 b s D d ≤ L := by
  constructor
  · intro h; exact h b ⟨hab, le_rfl⟩
  · intro h x hx
    exact le_trans (totalEQD2_monotoneOn hS (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1)
      (show b ∈ Set.Ioi 0 from lt_of_lt_of_le ha hab) hx.2) h

/-- **Tumour, summed dose, `S ≤ 0`.** The lower bound holds for every α/β in `[a, b]` iff it
holds at `b`. -/
theorem forall_Icc_le_totalEQD2_iff_of_nonpos {s : Finset ι} {D d : ι → ℝ} {a b L : ℝ}
    (hS : dirFactor s D d ≤ 0) (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, L ≤ totalEQD2 x s D d) ↔ L ≤ totalEQD2 b s D d := by
  constructor
  · intro h; exact h b ⟨hab, le_rfl⟩
  · intro h x hx
    exact le_trans h (totalEQD2_antitoneOn hS (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1)
      (show b ∈ Set.Ioi 0 from lt_of_lt_of_le ha hab) hx.2)

/-- **Tumour, summed dose, `S ≥ 0`.** The lower bound holds for every α/β in `[a, b]` iff it
holds at `a`. -/
theorem forall_Icc_le_totalEQD2_iff_of_nonneg {s : Finset ι} {D d : ι → ℝ} {a b L : ℝ}
    (hS : 0 ≤ dirFactor s D d) (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, L ≤ totalEQD2 x s D d) ↔ L ≤ totalEQD2 a s D d := by
  constructor
  · intro h; exact h a ⟨le_rfl, hab⟩
  · intro h x hx
    exact le_trans h (totalEQD2_monotoneOn hS (show a ∈ Set.Ioi 0 from ha)
      (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1) hx.1)

/-! ## Recovery factor (re-irradiation) -/

/-- The recovery-adjusted (residual) summed dose `Σ (1 - r i) EQD2 i` is the summed EQD2 of the
courses with total doses `(1 - r i) D i`, so all results above apply to it, with the factors
`r i` held fixed (not depending on α/β). -/
theorem recovered_eq_totalEQD2 (x : ℝ) (s : Finset ι) (r D d : ι → ℝ) :
    ∑ i ∈ s, (1 - r i) * EQD2 x (D i) (d i) = totalEQD2 x s (fun i => (1 - r i) * D i) d := by
  unfold totalEQD2
  exact Finset.sum_congr rfl (fun i _ => (EQD2_smul x (1 - r i) (D i) (d i)).symm)

/-- With recovery factors `r i ≤ 1` and `D i ≥ 0`: if every course has `d i ≥ 2`, then the
direction factor of the residual doses `(1 - r i) D i` is `≤ 0`. (Only this case is proved. When
some courses have `d i < 2` and others `d i > 2`, the residual direction factor can differ in
sign from the unadjusted one.) -/
theorem dirFactor_recovered_nonpos {s : Finset ι} {r D d : ι → ℝ}
    (hr : ∀ i ∈ s, r i ≤ 1) (hD : ∀ i ∈ s, 0 ≤ D i) (hd : ∀ i ∈ s, 2 ≤ d i) :
    dirFactor s (fun i => (1 - r i) * D i) d ≤ 0 := by
  unfold dirFactor
  apply Finset.sum_nonpos
  intro i hi
  have h1 : 0 ≤ (1 - r i) * D i := mul_nonneg (by linarith [hr i hi]) (hD i hi)
  exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith [hd i hi])

/-- The remaining allowance `L - (1 - r) E` after a previous course with EQD2 `E > 0` grows
strictly with the recovery factor `r`. -/
theorem remaining_strictMono {L E : ℝ} (hE : 0 < E) :
    StrictMono (fun r : ℝ => L - (1 - r) * E) := by
  intro r₁ r₂ h
  simp only
  nlinarith

/-! ## Uneven fractions -/

/-- BED of a course with fraction doses `d i`, `i ∈ s`. -/
noncomputable def fracBED (x : ℝ) (s : Finset ι) (d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, d i * (1 + d i / x)

/-- `fracBED = Σ d i + (Σ d i²) / x`. -/
theorem fracBED_eq (x : ℝ) (s : Finset ι) (d : ι → ℝ) :
    fracBED x s d = ∑ i ∈ s, d i + (∑ i ∈ s, d i ^ 2) / x := by
  unfold fracBED
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Equal fractions: `n` fractions of `c` Gy give `BED x (n c) c`. -/
theorem fracBED_const (x c : ℝ) (s : Finset ι) :
    fracBED x s (fun _ => c) = BED x (s.card * c) c := by
  unfold fracBED BED
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- BED is additive over fractions: splitting the fractions into two groups adds the BEDs. -/
theorem fracBED_union [DecidableEq ι] (x : ℝ) {s t : Finset ι} (h : Disjoint s t)
    (d : ι → ℝ) : fracBED x (s ∪ t) d = fracBED x s d + fracBED x t d := by
  unfold fracBED
  exact Finset.sum_union h

/-- **Equal fractions give the smallest BED.** For `x > 0` and a nonempty set of `n` fractions
with total dose `D = Σ d i`, the BED of `n` equal fractions of `D/n` is at most the BED of the
actual (possibly uneven) fractions. (So using the mean dose per fraction never overestimates
the BED.) -/
theorem BED_mean_le_fracBED {x : ℝ} (hx : 0 < x) {s : Finset ι} (hs : s.Nonempty)
    (d : ι → ℝ) :
    BED x (∑ i ∈ s, d i) ((∑ i ∈ s, d i) / s.card) ≤ fracBED x s d := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := d)
  rw [fracBED_eq, BED_eq]
  have key : (∑ i ∈ s, d i) * ((∑ i ∈ s, d i) / s.card) / x ≤ (∑ i ∈ s, d i ^ 2) / x := by
    apply div_le_div_of_nonneg_right _ hx.le
    rw [← mul_div_assoc, div_le_iff₀ hn]
    nlinarith
  linarith

/-- **Iso-effect for every α/β.** Two fraction patterns `d` on `s` and `e` on `t` have the same
BED for every α/β `> 0` iff they have the same total dose and the same sum of squared fraction
doses. -/
theorem fracBED_eq_forall_iff {κ : Type*} (s : Finset ι) (d : ι → ℝ) (t : Finset κ)
    (e : κ → ℝ) :
    (∀ x : ℝ, 0 < x → fracBED x s d = fracBED x t e) ↔
      (∑ i ∈ s, d i = ∑ j ∈ t, e j ∧ ∑ i ∈ s, d i ^ 2 = ∑ j ∈ t, e j ^ 2) := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    rw [fracBED_eq, fracBED_eq] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ x _
    rw [fracBED_eq, fracBED_eq, h1, h2]

/-! ## How much uneven fractions add to the BED -/

/-- Expansion of a weighted sum of squared deviations from any value `m`:
`Σ w i (d i - m)² = Σ w i d i² - 2 m Σ w i d i + m² Σ w i` (pure algebra, no hypothesis). -/
theorem sum_mul_sq_sub_eq (s : Finset ι) (w d : ι → ℝ) (m : ℝ) :
    ∑ i ∈ s, w i * (d i - m) ^ 2 =
      ∑ i ∈ s, w i * d i ^ 2 - 2 * m * ∑ i ∈ s, w i * d i + m ^ 2 * ∑ i ∈ s, w i := by
  have h : ∀ i ∈ s, w i * (d i - m) ^ 2 = w i * d i ^ 2 - 2 * m * (w i * d i) + m ^ 2 * w i :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- Weighted sum of squared deviations from the weighted mean: for weights `w` with
`W = Σ w i ≠ 0` and weighted mean `m = (Σ w i d i) / W`,
`Σ w i (d i - m)² = Σ w i d i² - (Σ w i d i)² / W`. With all weights 1 this is
`n × (variance)`. -/
theorem sum_mul_sq_sub_wmean (s : Finset ι) (w d : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i * (d i - (∑ j ∈ s, w j * d j) / ∑ j ∈ s, w j) ^ 2 =
      ∑ i ∈ s, w i * d i ^ 2 - (∑ i ∈ s, w i * d i) ^ 2 / ∑ i ∈ s, w i := by
  rw [sum_mul_sq_sub_eq]
  field_simp
  ring

/-- **How much uneven fractions add to the BED.** For `x > 0` and a nonempty set of `n`
fractions with fraction doses `d i` and mean `m = (Σ d i) / n`,

`fracBED - BED(Σ d i, m) = (Σ (d i - m)²) / x`,

i.e. (number of fractions) × (variance of the fraction doses) / (α/β). This is the exact size of
the gap in `BED_mean_le_fracBED`. -/
theorem fracBED_sub_BED_mean {x : ℝ} (hx : 0 < x) {s : Finset ι} (hs : s.Nonempty)
    (d : ι → ℝ) :
    fracBED x s d - BED x (∑ i ∈ s, d i) ((∑ i ∈ s, d i) / s.card) =
      (∑ i ∈ s, (d i - (∑ j ∈ s, d j) / s.card) ^ 2) / x := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hx' : x ≠ 0 := hx.ne'
  have h := sum_mul_sq_sub_wmean s (fun _ => (1 : ℝ)) d (by simpa using hn)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, fracBED_eq, BED_eq]
  field_simp
  ring

/-- **Equality case.** For `x > 0` and a nonempty set of fractions: the BED of the actual
fractions equals the BED computed with the mean dose per fraction iff every fraction dose equals
the mean. -/
theorem fracBED_eq_BED_mean_iff {x : ℝ} (hx : 0 < x) {s : Finset ι} (hs : s.Nonempty)
    (d : ι → ℝ) :
    fracBED x s d = BED x (∑ i ∈ s, d i) ((∑ i ∈ s, d i) / s.card) ↔
      ∀ i ∈ s, d i = (∑ j ∈ s, d j) / s.card := by
  rw [← sub_eq_zero, fracBED_sub_BED_mean hx hs, div_eq_zero_iff, or_iff_left hx.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sub_eq_zero]

/-- **Equality case, second form.** For `x > 0` and a nonempty set of fractions: the BED of the
actual fractions equals the BED computed with the mean dose per fraction iff all fractions have
the same dose. -/
theorem fracBED_eq_BED_mean_iff_const {x : ℝ} (hx : 0 < x) {s : Finset ι} (hs : s.Nonempty)
    (d : ι → ℝ) :
    fracBED x s d = BED x (∑ i ∈ s, d i) ((∑ i ∈ s, d i) / s.card) ↔
      ∀ i ∈ s, ∀ j ∈ s, d i = d j := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [fracBED_eq_BED_mean_iff hx hs]
  constructor
  · intro h i hi j hj
    rw [h i hi, h j hj]
  · intro h i hi
    have e : ∑ j ∈ s, d j = s.card * d i := by
      rw [Finset.sum_congr rfl (fun j hj => h j hj i hi), Finset.sum_const, nsmul_eq_mul]
    rw [e, mul_div_cancel_left₀ _ hn]

end LQ
