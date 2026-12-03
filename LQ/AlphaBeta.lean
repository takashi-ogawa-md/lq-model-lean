import LQ.Basic

/-!
# How EQD2 depends on the α/β ratio

For a fixed schedule (total dose `D`, dose per fraction `d`), look at
`x ↦ EQD2 x D d = D (d + x) / (2 + x)` on `x > 0`. The key identity is

`EQD2 y D d - EQD2 x D d = D (2 - d) (y - x) / ((2 + x)(2 + y))`,

so (for `D > 0`, on positive α/β) EQD2 falls with α/β exactly when `d > 2`, rises exactly when
`d < 2`, and does not depend on α/β exactly when `d = 2`. Consequently, when α/β is only known to
lie in an interval `[a, b]` with `0 < a ≤ b`, the largest (and the smallest) EQD2 is reached at
an end point (for `D ≥ 0`): for `d ≥ 2` the largest value is at `a` (the smallest α/β), for
`d ≤ 2` at `b`. For organs at risk (an upper limit: "is `EQD2 ≤ L` met for every α/β in
`[a, b]`?") this is the end point to check; for the tumour (a lower limit: "is `EQD2 ≥ L` met for
every α/β?") it is the other end point. For `d = 2` or `D = 0` EQD2 does not depend on α/β, and
either end point can be used. Without any knowledge of α/β (only `x > 0`), for `D > 0` and
`d ≠ 2` EQD2 lies strictly between `D` and `D d / 2`.

Since `EQD2 = D + D (d - 2) / (2 + x)`, EQD2 is convex in α/β on `x > 0` for `d ≥ 2` and concave
for `d ≤ 2` (`D ≥ 0`). By Jensen's inequality, when α/β is uncertain (finitely many values
`xs i > 0` with weights `w i ≥ 0` summing to 1), the EQD2 at the mean α/β is at most the mean
EQD2 for `d ≥ 2`, and at least for `d ≤ 2`.
-/

namespace LQ

/-- Key identity: the change of EQD2 when α/β goes from `x` to `y`. -/
theorem EQD2_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (D d : ℝ) :
    EQD2 y D d - EQD2 x D d = D * (2 - d) * (y - x) / ((2 + x) * (2 + y)) := by
  have h1 : 2 + x ≠ 0 := by positivity
  have h2 : 2 + y ≠ 0 := by positivity
  rw [EQD2_eq hx, EQD2_eq hy]
  field_simp
  ring

/-- For `d ≥ 2` and `D ≥ 0`, EQD2 does not increase with α/β. -/
theorem EQD2_antitoneOn {D d : ℝ} (hD : 0 ≤ D) (hd : 2 ≤ d) :
    AntitoneOn (fun x => EQD2 x D d) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have e := EQD2_sub hx hy D d
  have : D * (2 - d) * (y - x) / ((2 + x) * (2 + y)) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos hD (by linarith)
  show EQD2 y D d ≤ EQD2 x D d
  linarith

/-- For `d ≤ 2` and `D ≥ 0`, EQD2 does not decrease with α/β. -/
theorem EQD2_monotoneOn {D d : ℝ} (hD : 0 ≤ D) (hd : d ≤ 2) :
    MonotoneOn (fun x => EQD2 x D d) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have e := EQD2_sub hx hy D d
  have : 0 ≤ D * (2 - d) * (y - x) / ((2 + x) * (2 + y)) := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (mul_nonneg hD (by linarith)) (by linarith)
  show EQD2 x D d ≤ EQD2 y D d
  linarith

/-- **Main theorem (falling).** For `D > 0`: EQD2 strictly decreases with α/β on `x > 0`
if and only if `d > 2`. -/
theorem EQD2_strictAntiOn_iff {D d : ℝ} (hD : 0 < D) :
    StrictAntiOn (fun x => EQD2 x D d) (Set.Ioi 0) ↔ 2 < d := by
  constructor
  · intro h
    have h12 := h (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    have e := EQD2_sub (x := 1) (y := 2) (by norm_num) (by norm_num) D d
    simp only at h12
    by_contra hc
    rw [not_lt] at hc
    have : 0 ≤ D * (2 - d) * (2 - 1) / ((2 + 1) * (2 + 2)) := by
      apply div_nonneg _ (by norm_num)
      apply mul_nonneg (mul_nonneg hD.le (by linarith)) (by norm_num)
    linarith
  · intro hd x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    have e := EQD2_sub hx hy D d
    have : D * (2 - d) * (y - x) / ((2 + x) * (2 + y)) < 0 := by
      apply div_neg_of_neg_of_pos _ (by positivity)
      apply mul_neg_of_neg_of_pos _ (by linarith)
      exact mul_neg_of_pos_of_neg hD (by linarith)
    show EQD2 y D d < EQD2 x D d
    linarith

/-- **Main theorem (rising).** For `D > 0`: EQD2 strictly increases with α/β on `x > 0`
if and only if `d < 2`. -/
theorem EQD2_strictMonoOn_iff {D d : ℝ} (hD : 0 < D) :
    StrictMonoOn (fun x => EQD2 x D d) (Set.Ioi 0) ↔ d < 2 := by
  constructor
  · intro h
    have h12 := h (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    have e := EQD2_sub (x := 1) (y := 2) (by norm_num) (by norm_num) D d
    simp only at h12
    by_contra hc
    rw [not_lt] at hc
    have : D * (2 - d) * (2 - 1) / ((2 + 1) * (2 + 2)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      apply mul_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      exact mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)
    linarith
  · intro hd x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    have e := EQD2_sub hx hy D d
    have : 0 < D * (2 - d) * (y - x) / ((2 + x) * (2 + y)) := by
      apply div_pos _ (by positivity)
      exact mul_pos (mul_pos hD (by linarith)) (by linarith)
    show EQD2 x D d < EQD2 y D d
    linarith

/-- **Main theorem (constant).** For `D ≠ 0`: EQD2 is the same for every α/β `> 0` if and only
if `d = 2`. -/
theorem EQD2_const_iff {D d : ℝ} (hD : D ≠ 0) :
    (∀ x y : ℝ, 0 < x → 0 < y → EQD2 x D d = EQD2 y D d) ↔ d = 2 := by
  constructor
  · intro h
    have e := EQD2_sub (x := 1) (y := 2) (by norm_num) (by norm_num) D d
    rw [h 2 1 (by norm_num) (by norm_num), sub_self] at e
    have : D * (2 - d) = 0 := by
      have e' := e.symm
      field_simp at e'
      linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hD
    · linarith
  · rintro rfl x y hx hy
    rw [EQD2_two hx, EQD2_two hy]

/-- **Organ at risk, `d ≥ 2`.** For `D ≥ 0`, `0 < a ≤ b`: the constraint `EQD2 ≤ L` holds for
every α/β in `[a, b]` if and only if it holds for the smallest one, `a`. -/
theorem forall_Icc_EQD2_le_iff_of_two_le {D d a b L : ℝ} (hD : 0 ≤ D) (hd : 2 ≤ d)
    (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, EQD2 x D d ≤ L) ↔ EQD2 a D d ≤ L := by
  constructor
  · intro h; exact h a ⟨le_rfl, hab⟩
  · intro h x hx
    have := EQD2_antitoneOn hD hd (show a ∈ Set.Ioi 0 from ha)
      (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1) hx.1
    exact le_trans this h

/-- **Organ at risk, `d ≤ 2`.** For `D ≥ 0`, `0 < a ≤ b`: the constraint `EQD2 ≤ L` holds for
every α/β in `[a, b]` if and only if it holds for the largest one, `b`. -/
theorem forall_Icc_EQD2_le_iff_of_le_two {D d a b L : ℝ} (hD : 0 ≤ D) (hd : d ≤ 2)
    (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, EQD2 x D d ≤ L) ↔ EQD2 b D d ≤ L := by
  constructor
  · intro h; exact h b ⟨hab, le_rfl⟩
  · intro h x hx
    have := EQD2_monotoneOn hD hd (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1)
      (show b ∈ Set.Ioi 0 from lt_of_lt_of_le ha hab) hx.2
    exact le_trans this h

/-- **Tumour, `d ≥ 2`.** For `D ≥ 0`, `0 < a ≤ b`: `EQD2 ≥ L` holds for every α/β in `[a, b]`
if and only if it holds for the largest one, `b`. -/
theorem forall_Icc_le_EQD2_iff_of_two_le {D d a b L : ℝ} (hD : 0 ≤ D) (hd : 2 ≤ d)
    (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, L ≤ EQD2 x D d) ↔ L ≤ EQD2 b D d := by
  constructor
  · intro h; exact h b ⟨hab, le_rfl⟩
  · intro h x hx
    have := EQD2_antitoneOn hD hd (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1)
      (show b ∈ Set.Ioi 0 from lt_of_lt_of_le ha hab) hx.2
    exact le_trans h this

/-- **Tumour, `d ≤ 2`.** For `D ≥ 0`, `0 < a ≤ b`: `EQD2 ≥ L` holds for every α/β in `[a, b]`
if and only if it holds for the smallest one, `a`. -/
theorem forall_Icc_le_EQD2_iff_of_le_two {D d a b L : ℝ} (hD : 0 ≤ D) (hd : d ≤ 2)
    (ha : 0 < a) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, L ≤ EQD2 x D d) ↔ L ≤ EQD2 a D d := by
  constructor
  · intro h; exact h a ⟨le_rfl, hab⟩
  · intro h x hx
    have := EQD2_monotoneOn hD hd (show a ∈ Set.Ioi 0 from ha)
      (show x ∈ Set.Ioi 0 from lt_of_lt_of_le ha hx.1) hx.1
    exact le_trans h this

/-- **Bounds without any knowledge of α/β, `d > 2`.** For `D > 0` and every `x > 0`:
`D < EQD2 < D d / 2`. -/
theorem EQD2_bounds_of_two_lt {x D d : ℝ} (hx : 0 < x) (hD : 0 < D) (hd : 2 < d) :
    D < EQD2 x D d ∧ EQD2 x D d < D * d / 2 := by
  have h2 : 0 < 2 + x := by positivity
  rw [EQD2_eq hx]
  constructor
  · rw [lt_div_iff₀ h2]; nlinarith
  · rw [div_lt_div_iff₀ h2 (by norm_num)]; nlinarith [mul_pos hD hx]

/-- **Bounds without any knowledge of α/β, `d < 2`.** For `D > 0` and every `x > 0`:
`D d / 2 < EQD2 < D`. -/
theorem EQD2_bounds_of_lt_two {x D d : ℝ} (hx : 0 < x) (hD : 0 < D) (hd : d < 2) :
    D * d / 2 < EQD2 x D d ∧ EQD2 x D d < D := by
  have h2 : 0 < 2 + x := by positivity
  rw [EQD2_eq hx]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) h2]; nlinarith [mul_pos hD hx]
  · rw [div_lt_iff₀ h2]; nlinarith

/-! ## Convexity in α/β and Jensen's inequality -/

/-- Auxiliary inequality behind the convexity of `x ↦ 1/(2 + x)` on `x > 0`: for `x, y > 0`
and weights `a, b ≥ 0` with `a + b = 1`,
`1 / (2 + (a x + b y)) ≤ a / (2 + x) + b / (2 + y)`. -/
theorem one_div_two_add_convex_aux {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    1 / (2 + (a * x + b * y)) ≤ a * (1 / (2 + x)) + b * (1 / (2 + y)) := by
  obtain rfl : b = 1 - a := by linarith
  have hp : 0 < 2 + (a * x + (1 - a) * y) := by
    nlinarith [mul_nonneg ha hx.le, mul_nonneg hb hy.le]
  have hu : 0 < 2 + x := by positivity
  have hv : 0 < 2 + y := by positivity
  rw [show a * (1 / (2 + x)) + (1 - a) * (1 / (2 + y)) =
      (a * (2 + y) + (1 - a) * (2 + x)) / ((2 + x) * (2 + y)) by field_simp,
    div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- For `x > 0`: `EQD2 = D + D (d - 2) · 1/(2 + x)`. -/
theorem EQD2_eq_add {x : ℝ} (hx : 0 < x) (D d : ℝ) :
    EQD2 x D d = D + D * (d - 2) * (1 / (2 + x)) := by
  have h : 2 + x ≠ 0 := by positivity
  rw [EQD2_eq hx]
  field_simp
  ring

/-- **Convexity, `d ≥ 2`.** For `D ≥ 0` and `d ≥ 2`, EQD2 is a convex function of the α/β
ratio on `x > 0`. -/
theorem EQD2_convexOn {D d : ℝ} (hD : 0 ≤ D) (hd : 2 ≤ d) :
    ConvexOn ℝ (Set.Ioi 0) (fun x => EQD2 x D d) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ioi, smul_eq_mul] at hx hy ⊢
  have hxy : 0 < a * x + b * y := by
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]
    · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hy
  rw [EQD2_eq_add hxy, EQD2_eq_add hx, EQD2_eq_add hy]
  have hK : 0 ≤ D * (d - 2) := mul_nonneg hD (by linarith)
  have key := mul_le_mul_of_nonneg_left (one_div_two_add_convex_aux hx hy ha hb hab) hK
  have e : a * (D + D * (d - 2) * (1 / (2 + x))) + b * (D + D * (d - 2) * (1 / (2 + y))) =
      D + D * (d - 2) * (a * (1 / (2 + x)) + b * (1 / (2 + y))) := by
    linear_combination D * hab
  rw [e]
  linarith

/-- **Concavity, `d ≤ 2`.** For `D ≥ 0` and `d ≤ 2`, EQD2 is a concave function of the α/β
ratio on `x > 0`. -/
theorem EQD2_concaveOn {D d : ℝ} (hD : 0 ≤ D) (hd : d ≤ 2) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x => EQD2 x D d) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ioi, smul_eq_mul] at hx hy ⊢
  have hxy : 0 < a * x + b * y := by
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]
    · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hy
  rw [EQD2_eq_add hxy, EQD2_eq_add hx, EQD2_eq_add hy]
  have hK : D * (d - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD (by linarith)
  have key := mul_le_mul_of_nonpos_left (one_div_two_add_convex_aux hx hy ha hb hab) hK
  have e : a * (D + D * (d - 2) * (1 / (2 + x))) + b * (D + D * (d - 2) * (1 / (2 + y))) =
      D + D * (d - 2) * (a * (1 / (2 + x)) + b * (1 / (2 + y))) := by
    linear_combination D * hab
  rw [e]
  linarith

/-- **Jensen, `d ≥ 2`.** Let the α/β ratio take the values `xs i > 0` with weights `w i ≥ 0`
summing to 1 (for example, a probability distribution expressing uncertainty about α/β).
For `D ≥ 0` and `d ≥ 2`, the EQD2 computed with the mean α/β is at most the weighted mean of
the EQD2 values: plugging in the mean α/β never overestimates the mean EQD2. -/
theorem EQD2_at_mean_le_mean_EQD2 {ι : Type*} {s : Finset ι} {w xs : ι → ℝ} {D d : ℝ}
    (hD : 0 ≤ D) (hd : 2 ≤ d) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hxs : ∀ i ∈ s, 0 < xs i) :
    EQD2 (∑ i ∈ s, w i * xs i) D d ≤ ∑ i ∈ s, w i * EQD2 (xs i) D d := by
  have h := (EQD2_convexOn hD hd).map_sum_le hw hw1 (fun i hi => Set.mem_Ioi.mpr (hxs i hi))
  simpa only [smul_eq_mul] using h

/-- **Jensen, `d ≤ 2`.** Same setting as `EQD2_at_mean_le_mean_EQD2`, but with `d ≤ 2`: the
inequality is reversed, so the EQD2 computed with the mean α/β is at least the weighted mean of
the EQD2 values. -/
theorem mean_EQD2_le_EQD2_at_mean {ι : Type*} {s : Finset ι} {w xs : ι → ℝ} {D d : ℝ}
    (hD : 0 ≤ D) (hd : d ≤ 2) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hxs : ∀ i ∈ s, 0 < xs i) :
    ∑ i ∈ s, w i * EQD2 (xs i) D d ≤ EQD2 (∑ i ∈ s, w i * xs i) D d := by
  have h := (EQD2_concaveOn hD hd).le_map_sum hw hw1 (fun i hi => Set.mem_Ioi.mpr (hxs i hi))
  simpa only [smul_eq_mul] using h

end LQ
