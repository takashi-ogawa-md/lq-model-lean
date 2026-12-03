import LQ.AlphaBeta

/-!
# Converting a dose constraint to a fixed number of fractions

A constraint "EQD2 ≤ L" is to be converted to `n` fractions: which dose per fraction `d ≥ 0`
gives exactly `EQD2 x (n d) d = n d (d + x)/(2 + x) = L`? For `x > 0`, `n > 0` and `L ≥ 0`
there is exactly one such `d` (`allowedD x n L`, given by the closed formula with a square
root); it is the unique `d ≥ 0` at which the limit is reached exactly, and a dose per fraction
`d ≥ 0` meets the constraint (`EQD2 ≤ L`) iff `d ≤ allowedD x n L`.

How the allowed dose depends on α/β is decided without the square root, by comparing two
solutions: it rises with α/β if `L > 2n`, falls if `0 < L < 2n`, and does not depend on α/β if
`L = 2n` (then it is 2 Gy) or `L = 0` (then it is 0). So when α/β is only known to lie in
`[a, b]` (`0 < a ≤ b`), the safe (smallest) allowed dose is at `a` if `L ≥ 2n` and at `b` if
`0 ≤ L ≤ 2n`; for `L = 0` and `L = 2n` both end points give the same value.

The square root is used only in the definition `allowedD` and in the proofs of
`allowedD_nonneg` and `allowedD_spec'`; the other results are derived from these, from
`allowedD_spec` and from the strict monotonicity in `d`.
-/

namespace LQ

/-- The dose per fraction `d ≥ 0` with `n d (d + x)/(2 + x) = L`:
`d = (−x + √(x² + 4 (L/n)(2 + x)))/2`. -/
noncomputable def allowedD (x n L : ℝ) : ℝ :=
  (-x + Real.sqrt (x ^ 2 + 4 * (L / n) * (2 + x))) / 2

/-- With `n` fractions of `d` Gy, EQD2 is strictly increasing in `d ≥ 0` (for `x, n > 0`). -/
theorem EQD2_fixed_strictMonoOn {x n : ℝ} (hx : 0 < x) (hn : 0 < n) :
    StrictMonoOn (fun d => EQD2 x (n * d) d) (Set.Ici 0) := by
  intro d₁ h₁ d₂ h₂ h
  simp only [Set.mem_Ici] at h₁ h₂
  simp only [EQD2_eq hx]
  apply div_lt_div_of_pos_right _ (by positivity)
  have : d₁ * (d₁ + x) < d₂ * (d₂ + x) := by nlinarith
  nlinarith

/-- `allowedD` is nonnegative (for `x > 0`, `n > 0`, `L ≥ 0`). -/
theorem allowedD_nonneg {x n L : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) :
    0 ≤ allowedD x n L := by
  unfold allowedD
  have h1 : x ^ 2 ≤ x ^ 2 + 4 * (L / n) * (2 + x) := by
    have : 0 ≤ 4 * (L / n) * (2 + x) := by positivity
    linarith
  have h2 : x ≤ Real.sqrt (x ^ 2 + 4 * (L / n) * (2 + x)) := by
    calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt h1
  linarith

/-- The defining equation in polynomial form: `n d (d + x) = L (2 + x)` for `d = allowedD`. -/
theorem allowedD_spec' {x n L : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) :
    n * allowedD x n L * (allowedD x n L + x) = L * (2 + x) := by
  have hdisc : 0 ≤ x ^ 2 + 4 * (L / n) * (2 + x) := by positivity
  have hs := Real.sq_sqrt hdisc
  have hnL : n * (L / n) = L := by field_simp
  unfold allowedD
  linear_combination (n / 4) * hs + (2 + x) * hnL

/-- **Existence.** `n` fractions of `allowedD x n L` give EQD2 exactly `L`. -/
theorem allowedD_spec {x n L : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) :
    EQD2 x (n * allowedD x n L) (allowedD x n L) = L := by
  rw [EQD2_eq hx, div_eq_iff (by positivity), ← allowedD_spec' hx hn hL]

/-- **Uniqueness.** If `n` fractions of `d ≥ 0` give EQD2 exactly `L`, then `d = allowedD`. -/
theorem allowedD_unique {x n L d : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (h : EQD2 x (n * d) d = L) : d = allowedD x n L :=
  (EQD2_fixed_strictMonoOn hx hn).injOn hd (allowedD_nonneg hx hn hL)
    (h.trans (allowedD_spec hx hn hL).symm)

/-- **The constraint.** For `d ≥ 0`: `n` fractions of `d` meet `EQD2 ≤ L` iff `d ≤ allowedD`. -/
theorem le_allowedD_iff {x n L d : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    d ≤ allowedD x n L ↔ EQD2 x (n * d) d ≤ L := by
  conv_rhs => rw [← allowedD_spec hx hn hL]
  exact ((EQD2_fixed_strictMonoOn hx hn).le_iff_le hd (allowedD_nonneg hx hn hL)).symm

/-- For `d ≥ 0`: `allowedD < d` iff `n` fractions of `d` exceed `L`. -/
theorem allowedD_lt_iff {x n L d : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    allowedD x n L < d ↔ L < EQD2 x (n * d) d := by
  conv_rhs => rw [← allowedD_spec hx hn hL]
  exact ((EQD2_fixed_strictMonoOn hx hn).lt_iff_lt (allowedD_nonneg hx hn hL) hd).symm

/-- For `d ≥ 0`: `d < allowedD` iff `n` fractions of `d` stay strictly below `L`. -/
theorem lt_allowedD_iff {x n L d : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    d < allowedD x n L ↔ EQD2 x (n * d) d < L := by
  conv_rhs => rw [← allowedD_spec hx hn hL]
  exact ((EQD2_fixed_strictMonoOn hx hn).lt_iff_lt hd (allowedD_nonneg hx hn hL)).symm

/-- `L = 0` allows no dose. -/
theorem allowedD_zero {x n : ℝ} (hx : 0 < x) (hn : 0 < n) : allowedD x n 0 = 0 :=
  (allowedD_unique hx hn le_rfl le_rfl (by rw [mul_zero, EQD2_eq hx]; ring)).symm

/-- For `L > 0` the allowed dose is positive. -/
theorem allowedD_pos {x n L : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 < L) :
    0 < allowedD x n L := by
  rw [lt_allowedD_iff hx hn hL.le le_rfl, mul_zero, EQD2_eq hx]
  simpa using hL

/-- The allowed dose is above 2 Gy iff `L > 2n`. -/
theorem two_lt_allowedD_iff {x n L : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) :
    2 < allowedD x n L ↔ 2 * n < L := by
  rw [lt_allowedD_iff hx hn hL (by norm_num), EQD2_two hx, mul_comm]

/-- The allowed dose is at most 2 Gy iff `L ≤ 2n`. -/
theorem allowedD_le_two_iff {x n L : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) :
    allowedD x n L ≤ 2 ↔ L ≤ 2 * n := by
  rw [← not_lt, two_lt_allowedD_iff hx hn hL, not_lt]

/-- The allowed dose is exactly 2 Gy iff `L = 2n`. -/
theorem allowedD_eq_two_iff {x n L : ℝ} (hx : 0 < x) (hn : 0 < n) (hL : 0 ≤ L) :
    allowedD x n L = 2 ↔ L = 2 * n := by
  constructor
  · intro h
    have := allowedD_spec hx hn hL
    rw [h, EQD2_two hx] at this
    linarith
  · intro h
    exact (allowedD_unique hx hn hL (by norm_num) (by rw [EQD2_two hx, h, mul_comm])).symm

/-- **Monotone in `L`.** A looser constraint allows a strictly larger dose per fraction. -/
theorem allowedD_strictMonoOn_L {x n : ℝ} (hx : 0 < x) (hn : 0 < n) :
    StrictMonoOn (fun L => allowedD x n L) (Set.Ici 0) := by
  intro L₁ h₁ L₂ h₂ h
  simp only [Set.mem_Ici] at h₁ h₂
  show allowedD x n L₁ < allowedD x n L₂
  rw [lt_allowedD_iff hx hn h₂ (allowedD_nonneg hx hn h₁), allowedD_spec hx hn h₁]
  exact h

/-- **More fractions, smaller dose per fraction.** For `L > 0` and `0 < n₁ < n₂`. -/
theorem allowedD_strictAnti_n {x n₁ n₂ L : ℝ} (hx : 0 < x) (hn₁ : 0 < n₁) (h : n₁ < n₂)
    (hL : 0 < L) : allowedD x n₂ L < allowedD x n₁ L := by
  have hn₂ : 0 < n₂ := hn₁.trans h
  have hd₁ := allowedD_pos hx hn₁ hL
  rw [allowedD_lt_iff hx hn₂ hL.le hd₁.le, EQD2_eq hx]
  have e := allowedD_spec' hx hn₁ hL.le
  rw [lt_div_iff₀ (by positivity)]
  have : 0 < allowedD x n₁ L * (allowedD x n₁ L + x) := by positivity
  nlinarith

/-- **More fractions, larger total dose.** For `L > 0` and `0 < n₁ < n₂`, the allowed total dose
`n · allowedD` is strictly larger with `n₂` fractions. -/
theorem allowedTotal_strictMono_n {x n₁ n₂ L : ℝ} (hx : 0 < x) (hn₁ : 0 < n₁) (h : n₁ < n₂)
    (hL : 0 < L) : n₁ * allowedD x n₁ L < n₂ * allowedD x n₂ L := by
  have hn₂ : 0 < n₂ := hn₁.trans h
  have hlt := allowedD_strictAnti_n hx hn₁ h hL
  have e₁ := allowedD_spec' hx hn₁ hL.le
  have e₂ := allowedD_spec' hx hn₂ hL.le
  have hd₂ := allowedD_pos hx hn₂ hL
  by_contra hc
  rw [not_lt] at hc
  have : n₂ * allowedD x n₂ L * (allowedD x n₂ L + x) <
      n₁ * allowedD x n₁ L * (allowedD x n₁ L + x) := by
    have hp : 0 < n₂ * allowedD x n₂ L := by positivity
    calc n₂ * allowedD x n₂ L * (allowedD x n₂ L + x)
        < n₂ * allowedD x n₂ L * (allowedD x n₁ L + x) := by
          apply mul_lt_mul_of_pos_left (by linarith) hp
      _ ≤ n₁ * allowedD x n₁ L * (allowedD x n₁ L + x) := by
          apply mul_le_mul_of_nonneg_right hc (by linarith [allowedD_nonneg hx hn₁ hL.le])
  linarith

/-! ## Dependence on α/β (no square root: comparison of two solutions) -/

/-- If `L ≥ 2n`, the allowed dose per fraction does not decrease with α/β. -/
theorem allowedD_monotoneOn {n L : ℝ} (hn : 0 < n) (hL : 2 * n ≤ L) :
    MonotoneOn (fun x => allowedD x n L) (Set.Ioi 0) := by
  have hL0 : 0 ≤ L := by linarith
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  show allowedD x n L ≤ allowedD y n L
  have hdx := allowedD_nonneg hx hn hL0
  have h2 : 2 ≤ allowedD x n L := by
    by_contra hc
    rw [not_le, allowedD_lt_iff hx hn hL0 (by norm_num), EQD2_two hx] at hc
    linarith
  rw [le_allowedD_iff hy hn hL0 hdx]
  calc EQD2 y (n * allowedD x n L) (allowedD x n L)
      ≤ EQD2 x (n * allowedD x n L) (allowedD x n L) :=
        EQD2_antitoneOn (mul_nonneg hn.le hdx) h2 (show x ∈ Set.Ioi 0 from hx)
          (show y ∈ Set.Ioi 0 from hy) hxy
    _ = L := allowedD_spec hx hn hL0

/-- If `0 ≤ L ≤ 2n`, the allowed dose per fraction does not increase with α/β. -/
theorem allowedD_antitoneOn {n L : ℝ} (hn : 0 < n) (hL0 : 0 ≤ L) (hL : L ≤ 2 * n) :
    AntitoneOn (fun x => allowedD x n L) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  show allowedD y n L ≤ allowedD x n L
  have hdy := allowedD_nonneg hy hn hL0
  have h2 : allowedD y n L ≤ 2 := (allowedD_le_two_iff hy hn hL0).mpr hL
  rw [le_allowedD_iff hx hn hL0 hdy]
  calc EQD2 x (n * allowedD y n L) (allowedD y n L)
      ≤ EQD2 y (n * allowedD y n L) (allowedD y n L) :=
        EQD2_monotoneOn (mul_nonneg hn.le hdy) h2 (show x ∈ Set.Ioi 0 from hx)
          (show y ∈ Set.Ioi 0 from hy) hxy
    _ = L := allowedD_spec hy hn hL0

/-- If `L > 2n`, the allowed dose per fraction strictly increases with α/β. -/
theorem allowedD_strictMonoOn {n L : ℝ} (hn : 0 < n) (hL : 2 * n < L) :
    StrictMonoOn (fun x => allowedD x n L) (Set.Ioi 0) := by
  have hL0 : 0 ≤ L := by linarith
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  show allowedD x n L < allowedD y n L
  have hdx := allowedD_nonneg hx hn hL0
  have h2 : 2 < allowedD x n L := (two_lt_allowedD_iff hx hn hL0).mpr hL
  rw [lt_allowedD_iff hy hn hL0 hdx]
  calc EQD2 y (n * allowedD x n L) (allowedD x n L)
      < EQD2 x (n * allowedD x n L) (allowedD x n L) :=
        (EQD2_strictAntiOn_iff (mul_pos hn (by linarith))).mpr h2 (show x ∈ Set.Ioi 0 from hx)
          (show y ∈ Set.Ioi 0 from hy) hxy
    _ = L := allowedD_spec hx hn hL0

/-- If `0 < L < 2n`, the allowed dose per fraction strictly decreases with α/β. -/
theorem allowedD_strictAntiOn {n L : ℝ} (hn : 0 < n) (hL0 : 0 < L) (hL : L < 2 * n) :
    StrictAntiOn (fun x => allowedD x n L) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  show allowedD y n L < allowedD x n L
  have hdy := allowedD_pos hy hn hL0
  have h2 : allowedD y n L < 2 :=
    lt_of_le_of_ne ((allowedD_le_two_iff hy hn hL0.le).mpr hL.le) (fun h => by
      have := (allowedD_eq_two_iff hy hn hL0.le).mp h
      linarith)
  rw [lt_allowedD_iff hx hn hL0.le hdy.le]
  calc EQD2 x (n * allowedD y n L) (allowedD y n L)
      < EQD2 y (n * allowedD y n L) (allowedD y n L) :=
        (EQD2_strictMonoOn_iff (mul_pos hn hdy)).mpr h2 (show x ∈ Set.Ioi 0 from hx)
          (show y ∈ Set.Ioi 0 from hy) hxy
    _ = L := allowedD_spec hy hn hL0.le

/-- **Main theorem (rising).** For `L ≥ 0`: the allowed dose strictly increases with α/β iff
`L > 2n`. -/
theorem allowedD_strictMonoOn_iff {n L : ℝ} (hn : 0 < n) (hL0 : 0 ≤ L) :
    StrictMonoOn (fun x => allowedD x n L) (Set.Ioi 0) ↔ 2 * n < L := by
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have h1 := h (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    have h2 := allowedD_antitoneOn hn hL0 hc (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    simp only at h1 h2
    linarith
  · exact allowedD_strictMonoOn hn

/-- **Main theorem (falling).** For `L ≥ 0`: the allowed dose strictly decreases with α/β iff
`0 < L < 2n`. -/
theorem allowedD_strictAntiOn_iff {n L : ℝ} (hn : 0 < n) (hL0 : 0 ≤ L) :
    StrictAntiOn (fun x => allowedD x n L) (Set.Ioi 0) ↔ 0 < L ∧ L < 2 * n := by
  constructor
  · intro h
    have h1 := h (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    simp only at h1
    constructor
    · rcases hL0.lt_or_eq with hL | hL
      · exact hL
      · subst hL
        rw [allowedD_zero (by norm_num) hn, allowedD_zero (by norm_num) hn] at h1
        exact absurd h1 (lt_irrefl 0)
    · by_contra hc
      rw [not_lt] at hc
      have h2 := allowedD_monotoneOn hn hc (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
      simp only at h2
      linarith
  · rintro ⟨h0, h2⟩
    exact allowedD_strictAntiOn hn h0 h2

/-- **Main theorem (constant).** For `n > 0`, `L ≥ 0`: the allowed dose is the same for every α/β `> 0` iff
`L = 0` or `L = 2n` (then it is 0 or 2 Gy). -/
theorem allowedD_const_iff {n L : ℝ} (hn : 0 < n) (hL0 : 0 ≤ L) :
    (∀ x y : ℝ, 0 < x → 0 < y → allowedD x n L = allowedD y n L) ↔ (L = 0 ∨ L = 2 * n) := by
  constructor
  · intro h
    have h12 := h 1 2 (by norm_num) (by norm_num)
    by_contra hc
    push Not at hc
    rcases lt_or_gt_of_ne hc.2 with hlt | hgt
    · have := allowedD_strictAntiOn hn (lt_of_le_of_ne hL0 (Ne.symm hc.1)) hlt
        (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (by norm_num)
      simp only at this
      linarith
    · have := allowedD_strictMonoOn hn hgt
        (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (by norm_num)
      simp only at this
      linarith
  · rintro (h | h) x y hx hy
    · subst h; rw [allowedD_zero hx hn, allowedD_zero hy hn]
    · rw [(allowedD_eq_two_iff hx hn hL0).mpr h, (allowedD_eq_two_iff hy hn hL0).mpr h]

/-- **Safe side, `L ≥ 2n`.** For `0 < a ≤ b`: a dose per fraction `d` is within the allowed
dose for every α/β in `[a, b]` iff it is within the allowed dose at the smallest α/β, `a`. -/
theorem forall_Icc_le_allowedD_iff_of_two_n_le {n L a b d : ℝ} (hn : 0 < n) (hL : 2 * n ≤ L)
    (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, d ≤ allowedD x n L) ↔ d ≤ allowedD a n L := by
  constructor
  · intro h; exact h a ⟨le_rfl, hab⟩
  · intro h x hx
    exact le_trans h (allowedD_monotoneOn hn hL (show a ∈ Set.Ioi 0 from ha)
      (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1) hx.1)

/-- **Safe side, `L ≤ 2n`.** For `0 < a ≤ b` and `L ≥ 0`: `d` is within the allowed dose for
every α/β in `[a, b]` iff it is within the allowed dose at the largest α/β, `b`. -/
theorem forall_Icc_le_allowedD_iff_of_le_two_n {n L a b d : ℝ} (hn : 0 < n) (hL0 : 0 ≤ L)
    (hL : L ≤ 2 * n) (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, d ≤ allowedD x n L) ↔ d ≤ allowedD b n L := by
  constructor
  · intro h; exact h b ⟨hab, le_rfl⟩
  · intro h x hx
    exact le_trans h (allowedD_antitoneOn hn hL0 hL (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1)
      (show b ∈ Set.Ioi 0 from lt_of_lt_of_le ha hab) hx.2)

end LQ
