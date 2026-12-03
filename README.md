# lq-model-lean

**The arithmetic of the linear-quadratic (LQ) model in radiotherapy: machine-checked proofs in Lean 4.**

DOI: [10.5281/zenodo.24781626](https://doi.org/10.5281/zenodo.24781626)

BED and EQD2 are used every day to compare radiotherapy schedules with different doses per
fraction. This repository contains Lean 4 (Mathlib) proofs of the basic relations between BED,
EQD2, total dose and dose per fraction, and of how EQD2 depends on the α/β ratio (α/β > 0 throughout this summary). The main
results: when α/β is only known to lie in an interval [a, b] with 0 < a ≤ b, whether a one-sided dose
constraint (EQD2 ≤ L or EQD2 ≥ L) holds for every α/β in the interval is decided, for a total dose D ≥ 0, at a single end point, and which end
point is decided by whether the dose per fraction is above or below 2 Gy (for several courses: by
the sign of S = Σ Dᵢ(2 − dᵢ), i.e., when the total dose is positive, by whether the
dose-weighted mean dose per fraction is above or below 2 Gy). An upper limit (EQD2 ≤ L, organ at
risk) and a lower limit (EQD2 ≥ L, tumour) are decided at opposite end points; for d = 2 Gy or
D = 0 either end point can be used. When an EQD2 limit L ≥ 0 is converted to a fixed number
n > 0 of fractions, the allowed dose per fraction is smallest at the lower end point a if
L > 2n Gy and at the upper end point b if 0 < L < 2n Gy; for L = 0 or L = 2n Gy both end points
give the same value. Several "shortcuts" are shown to err in one direction only: using the
mean dose per fraction for uneven fractions, summing the physical doses (and numbers of fractions nᵢ ≥ 0, Σ nᵢ > 0)
of several courses and converting the sum, with the same α/β, as one course of equal fractions (total dose / total
number of fractions), and converting the mean dose of a heterogeneously irradiated organ instead
of averaging the voxel EQD2 values with the same weights wⱼ ≥ 0, Σ wⱼ = 1 (all voxels share the
same number n > 0 of fractions and the same α/β, and each voxel receives equal fractions) — for
these three, with the exact size of the error (none of the three can overestimate) — and plugging in the weighted mean
of finitely many α/β values xᵢ > 0 (weights wᵢ ≥ 0, Σ wᵢ = 1, D ≥ 0) instead of averaging the
EQD2 values with the same weights (direction only, by Jensen's inequality; the direction is set by whether d is above or below
2 Gy). For hotspots (a region receiving δ times the prescribed dose in every fraction), the
hotspot BEDs of two schedules (D₁, d₁) and (D₂, d₂), with the same α/β and the same δ > 0, are
compared through an explicit threshold for δ when D₁d₁ ≠ D₂d₂ (≈ 1.47 for 26 Gy/5 fractions
versus 40 Gy/15 fractions with α/β = 3); when D₁d₁ = D₂d₂ the difference is simply δ(D₁ − D₂).
Finally, when two schedules (D₁, d₁) and (D₂, d₂) with D₁ ≠ D₂ are taken as iso-effective, the
only candidate for α/β in the LQ model is (D₂d₂ − D₁d₁)/(D₁ − D₂), and some α/β > 0 makes them
iso-effective exactly when this value is positive (for D₁ = D₂ the data do not determine α/β:
every α/β fits if D₁d₁ = D₂d₂, and none does otherwise). For D₁ ≠ D₂, an error ε in
the total dose D₁ (with d₁ unchanged) with Δ + ε ≠ 0 (Δ = D₁ − D₂ ≠ 0; i.e., the two total doses
are different and stay different) changes this value by exactly
−D₂(d₂ − d₁)ε/(Δ(Δ + ε)); for |ε| ≤ |Δ|/2 the size of the change is at least c|ε|/(2Δ²) and
at most 2c|ε|/Δ², where c = |D₂(d₂ − d₁)|. (Remark, not a separate formalized statement: if the two
schedules are iso-effective for α/β = x > 0 and d₁ ≥ 0, then c = |Δ|(x + d₁), so for a given α/β
these bounds are of order (x + d₁)|ε|/|Δ|.)

All statements are about the mathematical LQ model. They are not clinical recommendations, and
they say nothing about how well the LQ model describes a given tissue or schedule.

## What is proved

Notation: x α/β ratio (Gy, x > 0), D total dose, d dose per fraction (both received by the tissue
in question), BED = D(1 + d/x), EQD2 = BED/(1 + 2/x) = D(d + x)/(2 + x).
In the table below, doses per fraction (d, dᵢ, d₁, d₂) are ≥ 0 and, in the FixedFractions rows,
n > 0 and L ≥ 0; each row lists its further conditions (some theorems need less; see the Lean
statements).

| File | Lean name(s) | Statement (plain words) |
|---|---|---|
| Basic | `BED`, `EQD`, `EQD2`, `BED_eq`, `BED_eq_div`, `EQD_eq`, `EQD2_eq`, `EQD2_eq_BED_div`, `BED_eq_EQD2_mul` | Definitions and the usual formulas for BED, EQD_r (r-Gy fractions) and EQD2. |
| Basic | `EQD_self`, `EQD2_two` | With fractions of exactly r Gy (2 Gy), EQD_r (EQD2) equals the physical dose, for every α/β > 0 (and r ≥ 0). |
| Basic | `BED_eq_iff_EQD2_eq`, `BED_le_iff_EQD2_le` | For one α/β, equal (larger or equal) BED ⟺ equal (larger or equal) EQD2. |
| Basic | `BED_add`, `BED_smul`, `EQD2_add`, `EQD2_smul`, `BED_strictMono_d`, `EQD2_strictMono_d`, `BED_pos`, `EQD2_pos` | Linear in the total dose (for a fixed dose per fraction); strictly increasing in the dose per fraction (D > 0); positive for D > 0, d ≥ 0. |
| Conversion | `isoD`, `BED_isoD`, `isoD_unique`, `isoD_strictAntiOn` | For the same BED B > 0, the larger the dose per fraction, the smaller the total dose. |
| Conversion | `convert`, `BED_convert`, `EQD2_eq_convert`, `EQD_eq_convert`, `BED_eq_iff_convert` | Conversion between dose per fraction d₁ and d₂ keeps the BED; EQD2 is the conversion to 2 Gy. |
| Conversion | `convert_convert`, `convert_trans`, `convert_self` | With one α/β, converting there and back gives the original dose, and the intermediate schedule does not matter. |
| Conversion | `convert_path_dependent` | With different α/β ratios this can fail: one counterexample (60 Gy/3 Gy → 2 Gy with α/β = 2 → back with α/β = 10 ≠ 60 Gy). |
| AlphaBeta | `EQD2_sub` | Key identity (x, y > 0): EQD2(y) − EQD2(x) = D(2 − d)(y − x)/((2 + x)(2 + y)). |
| AlphaBeta | `EQD2_strictAntiOn_iff`, `EQD2_strictMonoOn_iff`, `EQD2_const_iff`, `EQD2_antitoneOn`, `EQD2_monotoneOn` | For D > 0: EQD2 strictly falls with α/β ⟺ d > 2; strictly rises ⟺ d < 2; does not depend on α/β ⟺ d = 2 (`EQD2_const_iff` needs only D ≠ 0). For D ≥ 0, the non-strict versions: EQD2 does not increase with α/β if d ≥ 2 and does not decrease if d ≤ 2. |
| AlphaBeta | `forall_Icc_EQD2_le_iff_of_two_le`, `forall_Icc_EQD2_le_iff_of_le_two` | Organ at risk (D ≥ 0, 0 < a ≤ b): "EQD2 ≤ L for every α/β in [a, b]" ⟺ it holds at a (d ≥ 2) or at b (d ≤ 2). |
| AlphaBeta | `forall_Icc_le_EQD2_iff_of_two_le`, `forall_Icc_le_EQD2_iff_of_le_two` | Tumour (D ≥ 0, 0 < a ≤ b): "EQD2 ≥ L for every α/β in [a, b]" ⟺ it holds at b (d ≥ 2) or at a (d ≤ 2). |
| AlphaBeta | `EQD2_bounds_of_two_lt`, `EQD2_bounds_of_lt_two` | For D > 0 and d ≠ 2, for every α/β > 0, EQD2 lies strictly between D and D·d/2. |
| AlphaBeta | `EQD2_eq_add`, `one_div_two_add_convex_aux`, `EQD2_convexOn`, `EQD2_concaveOn` | As a function of α/β on (0, ∞), EQD2 = D + D(d − 2)/(2 + x) is convex for d ≥ 2 and concave for d ≤ 2 (D ≥ 0). |
| AlphaBeta | `EQD2_at_mean_le_mean_EQD2`, `mean_EQD2_le_EQD2_at_mean` | Jensen (D ≥ 0): with α/β values xᵢ > 0 and weights wᵢ ≥ 0, Σwᵢ = 1, EQD2 at the mean α/β ≤ the weighted mean of the EQD2 values for d ≥ 2 (reversed for d ≤ 2). |
| Cumulative | `totalEQD2`, `dirFactor`, `totalEQD2_eq`, `dirFactor_eq`, `dirFactor_neg_iff`, `dirFactor_pos_iff`, `totalEQD2_sub` | Summed EQD2 of several courses; when α/β increases (both values > 0), the change has the sign of S = Σ Dᵢ(2 − dᵢ). S < 0 ⟺ Σ Dᵢdᵢ > 2 Σ Dᵢ (for Σ Dᵢ > 0: the dose-weighted mean dose per fraction is above 2 Gy). |
| Cumulative | `totalEQD2_strictAntiOn_iff`, `totalEQD2_strictMonoOn_iff`, `totalEQD2_const_iff`, `totalEQD2_antitoneOn`, `totalEQD2_monotoneOn` | On α/β > 0, summed EQD2 strictly falls with α/β ⟺ S < 0; strictly rises ⟺ S > 0; constant ⟺ S = 0. |
| Cumulative | `forall_Icc_totalEQD2_le_iff_of_nonpos`, `…_of_nonneg`, `forall_Icc_le_totalEQD2_iff_of_nonpos`, `…_of_nonneg` | The end-point theorems for summed (for example re-irradiation) doses. |
| Cumulative | `recovered_eq_totalEQD2`, `dirFactor_recovered_nonpos`, `remaining_strictMono` | With assumed recovery factors rᵢ (fixed numbers that do not change with α/β), the recovery-adjusted residual EQD2 Σ(1 − rᵢ)EQD2ᵢ is again a summed EQD2, of the doses (1 − rᵢ)Dᵢ; its direction factor is Σ(1 − rᵢ)Dᵢ(2 − dᵢ), which can differ in sign from S (not formalized). Formalized special case (`dirFactor_recovered_nonpos`): if rᵢ ≤ 1, Dᵢ ≥ 0 and dᵢ ≥ 2 for every course, it is ≤ 0; the remaining allowance L − (1 − r)E grows with r (E > 0). |
| Cumulative | `fracBED`, `fracBED_eq`, `fracBED_const`, `fracBED_union` | BED of uneven fractions: Σdᵢ + (Σdᵢ²)/x, additive over fractions. |
| Cumulative | `BED_mean_le_fracBED` | Same total dose and number of fractions: equal fractions give the smallest BED (the mean dose per fraction never overestimates the BED). |
| Cumulative | `fracBED_eq_forall_iff` | Two fraction patterns have the same BED for every α/β > 0 ⟺ same total dose and same Σdᵢ². |
| Cumulative | `sum_mul_sq_sub_eq`, `sum_mul_sq_sub_wmean` | Algebra: for Σwᵢ ≠ 0 and the weighted mean m, Σwᵢ(dᵢ − m)² = Σwᵢdᵢ² − (Σwᵢdᵢ)²/Σwᵢ. |
| Cumulative | `fracBED_sub_BED_mean`, `fracBED_eq_BED_mean_iff`, `fracBED_eq_BED_mean_iff_const` | Uneven fractions: BED − BED(mean dose per fraction) = Σ(dᵢ − m)²/x = (number of fractions) × (variance)/(α/β); zero ⟺ all fractions equal. |
| Summation | `totalEQD2_sub_EQD2_sum`, `EQD2_sum_le_totalEQD2`, `EQD2_sum_eq_totalEQD2_iff` | Courses of nᵢ ≥ 0 fractions of dᵢ Gy (Σnᵢ > 0), all with the same α/β x: adding the physical doses first (equal fractions of total dose / total number of fractions) and then converting gives at most the sum of the EQD2s; the gap is Σnᵢ(dᵢ − m)²/(2 + x); equal ⟺ every course with nᵢ > 0 has the same dose per fraction m. |
| Summation | `EQD2_add_sub_lumped`, `EQD2_lumped_le_add`, `EQD2_lumped_eq_add_iff` | Two courses D₁ (d₁ Gy fractions), D₂ (d₂ Gy fractions), all positive: the gap is D₁D₂(d₁ − d₂)²/((D₁d₂ + D₂d₁)(2 + x)); equal ⟺ d₁ = d₂. |
| Spatial | `spatial_EQD2_sub`, `EQD2_mean_dose_le`, `EQD2_mean_dose_eq_iff` | Voxels with weights wⱼ ≥ 0 (Σwⱼ = 1), doses Dⱼ in the same n > 0 fractions and with the same α/β x, each voxel receiving the same dose Dⱼ/n in every fraction: EQD2 of the mean dose ≤ weighted mean of the voxel EQD2s; the gap is (weighted dose variance)/(n(2 + x)); equal ⟺ the dose is uniform where wⱼ > 0. |
| FixedFractions | `allowedD`, `allowedD_nonneg`, `allowedD_spec`, `allowedD_spec'`, `allowedD_unique`, `EQD2_fixed_strictMonoOn` | Converting an EQD2 limit L ≥ 0 to n > 0 fractions: exactly one dose per fraction d ≥ 0 reaches the limit exactly (EQD2 = L), d = (−x + √(x² + 4(L/n)(2 + x)))/2. |
| FixedFractions | `le_allowedD_iff`, `lt_allowedD_iff`, `allowedD_lt_iff`, `allowedD_zero`, `allowedD_pos` | For d ≥ 0: n fractions of d meet EQD2 ≤ L ⟺ d ≤ allowedD. |
| FixedFractions | `two_lt_allowedD_iff`, `allowedD_le_two_iff`, `allowedD_eq_two_iff` | The allowed dose is above / at most / exactly 2 Gy ⟺ L > 2n / L ≤ 2n / L = 2n. |
| FixedFractions | `allowedD_strictMonoOn_L`, `allowedD_strictAnti_n`, `allowedTotal_strictMono_n` | A looser limit allows more; more fractions allow a smaller dose per fraction but a larger total dose (L > 0). |
| FixedFractions | `allowedD_monotoneOn`, `allowedD_antitoneOn`, `allowedD_strictMonoOn`, `allowedD_strictAntiOn`, `allowedD_strictMonoOn_iff`, `allowedD_strictAntiOn_iff`, `allowedD_const_iff` | The allowed dose strictly rises with α/β ⟺ L > 2n; strictly falls ⟺ 0 < L < 2n; does not depend on α/β ⟺ L = 0 or L = 2n. Proved by comparing two solutions, without the square root. |
| FixedFractions | `forall_Icc_le_allowedD_iff_of_two_n_le`, `forall_Icc_le_allowedD_iff_of_le_two_n` | When α/β is only known to lie in [a, b] (0 < a ≤ b): d is within the allowed dose for every α/β in [a, b] ⟺ it is within the allowed dose at a (L ≥ 2n) or at b (0 ≤ L ≤ 2n). |
| TherapeuticRatio | `oarBED`, `oarBED_eq`, `oarBED_sub`, `oarBED_sub'`, `oar_factor_pos` | Tumour BED fixed at B (α/β x_T), organ at risk (α/β x_O) receiving the fraction δ of the tumour dose in every fraction: closed form and key identity for the organ BED. |
| TherapeuticRatio | `oarBED_strictMonoOn_iff`, `oarBED_strictAntiOn_iff`, `oarBED_const_iff`, `hypofractionation_favourable_iff` | For x_T, x_O > 0, δ > 0, B > 0, as a function of the tumour dose per fraction d ≥ 0: the organ BED strictly rises ⟺ δ x_T > x_O; strictly falls ⟺ δ x_T < x_O, i.e. δ < x_O/x_T (hypofractionation lowers the organ BED); constant ⟺ δ x_T = x_O. |
| Hotspot | `hotspot_BED_eq`, `hotspot_BED_sub_mul` | A hotspot receiving δ times the dose (total δD in fractions of δd): BED = δD + δ²Dd/x; the signed difference BED(δD, δd) − δ × the nominal BED is δ(δ − 1)Dd/x ("double trouble"): for x, D, d > 0 it is positive if δ > 1 and negative if 0 < δ < 1; it is zero if D = 0, d = 0 or δ = 1. |
| Hotspot | `hotspot_strictMonoOn_iff`, `coldspot_strictAntiOn_iff`, `hotspot_const_iff` | Schedules with the same nominal BED B > 0 (same α/β), δ > 0: the hotspot BED strictly rises with the dose per fraction ⟺ δ > 1; strictly falls ⟺ δ < 1 (cold spot); constant ⟺ δ = 1. |
| Hotspot | `hotspotThreshold`, `hotspot_BED_sub`, `hotspot_BED_sub_threshold` | Two schedules (D₁, d₁), (D₂, d₂), with the same α/β x and the same δ: BED(δD₁, δd₁) − BED(δD₂, δd₂) = δ((D₁ − D₂) + δ(D₁d₁ − D₂d₂)/x) = δ(D₁d₁ − D₂d₂)/x · (δ − t), with threshold t = x(D₂ − D₁)/(D₁d₁ − D₂d₂) (for D₁d₁ ≠ D₂d₂). |
| Hotspot | `hotspot_BED_lt_iff_threshold_lt`, `hotspot_BED_lt_iff_lt_threshold`, `hotspot_BED_eq_iff_threshold`, `hotspot_EQD2_lt_iff_threshold_lt`, `hotspot_EQD2_eq_iff_threshold`, `one_lt_hotspotThreshold_iff` | If D₂d₂ < D₁d₁, x > 0 and δ > 0: the hotspot of schedule 1 has a larger BED (EQD2) ⟺ δ > t, the same ⟺ δ = t, a smaller one ⟺ δ < t; t > 1 ⟺ schedule 1 has the smaller nominal BED. |
| AlphaBetaFit | `alphaBetaFit`, `BED_eq_iff_mul_sub`, `alphaBetaFit_eq`, `BED_eq_iff_alphaBetaFit` | Two schedules (D₁, d₁), (D₂, d₂): for x > 0, equal BED ⟺ x(D₁ − D₂) = D₂d₂ − D₁d₁; for D₁ ≠ D₂, equal BED ⟺ x = (D₂d₂ − D₁d₁)/(D₁ − D₂) = D₂(d₂ − d₁)/(D₁ − D₂) − d₁. |
| AlphaBetaFit | `BED_eq_iff_of_D_eq`, `alphaBetaFit_pos_iff`, `exists_pos_BED_eq_iff` | For D₁ = D₂, equal BED ⟺ D₁d₁ = D₂d₂, whatever x > 0 (every α/β fits or none does). Some α/β > 0 gives equal BED ⟺ D₁ ≠ D₂ and (D₂d₂ − D₁d₁)(D₁ − D₂) > 0, or D₁ = D₂ and D₁d₁ = D₂d₂. |
| AlphaBetaFit | `alphaBetaFit_sub`, `abs_alphaBetaFit_sub_le`, `le_abs_alphaBetaFit_sub` | Replacing D₁ by D₁ + ε (Δ = D₁ − D₂ ≠ 0, Δ + ε ≠ 0) changes the back-calculated value by exactly −D₂(d₂ − d₁)ε/(Δ(Δ + ε)); its absolute value is at most 2c\|ε\|/Δ² for \|ε\| ≤ \|Δ\|/2 and at least c\|ε\|/(2Δ²) for \|ε\| < \|Δ\|, where c = \|D₂(d₂ − d₁)\|. |

The table is a guide; the Lean statements, with their exact hypotheses, are the authoritative
versions. Every theorem has a docstring, but some docstrings name only the main hypotheses;
standing assumptions such as α/β > 0, doses per fraction ≥ 0, n > 0 or 0 < a ≤ b are not always repeated there (nor in the overviews at the top of each file).

## Model and assumptions

* Only the arithmetic of the LQ model is formalized: BED = D(1 + d/x) and the quantities derived
  from it. Not covered: the time factor (repopulation), incomplete repair between fractions,
  dose rate, and the modification of the LQ model at high doses per fraction (LQ-L and similar
  models).
* d is the dose per fraction received by the tissue or organ in question, not necessarily the
  prescribed dose per fraction (for an organ at risk in a hypofractionated plan, d may be below
  2 Gy, which reverses the direction of the end-point theorems).
* Every theorem that needs α/β > 0 assumes it. A few algebraic identities (for example `BED_eq`,
  `BED_add`, `EQD2_add`, `fracBED_eq`, `hotspot_BED_eq`, `hotspot_BED_sub`) have no hypothesis on
  α/β and are stated for every real α/β (at α/β = 0 some of them rely on Lean's convention that
  division by zero gives zero); they are meaningful only for α/β > 0.
* The numbers of fractions n, nᵢ in `FixedFractions.lean`, `Summation.lean` and `Spatial.lean`
  are real numbers (only n > 0, or nᵢ ≥ 0 with Σ nᵢ > 0, is used); the results therefore include whole numbers
  of fractions as a special case. Conversely, a total dose given by `isoD` or `convert` need
  not correspond to a whole number of fractions, and a dose per fraction d = 0 with D > 0 is an
  algebraic boundary case, not a deliverable schedule.
* In `Spatial.lean` each voxel is assumed to receive the same dose in every fraction (dose per
  fraction Dⱼ/n). The same total dose in the same number of unequal fractions (for example
  1 + 3 Gy instead of 2 + 2 Gy) has a different BED; see `fracBED`.
* `TherapeuticRatio.lean` and `Hotspot.lean` assume that the organ or hotspot receives a fixed
  fraction δ of the reference dose in every fraction (so its dose per fraction is δ times the
  reference dose per fraction), and use BED as the measure of effect. In `Hotspot.lean` both
  schedules are evaluated with the same α/β.
* Recovery factors in re-irradiation (`Cumulative.lean`) are inputs, held fixed when α/β varies;
  the library does not model or justify any particular value.
* The square root appears only in `FixedFractions.lean` (in the definition of `allowedD` and in
  the proofs of `allowedD_nonneg` and `allowedD_spec'`); the other proofs there do not use
  properties of the square root directly, and the dependence on α/β is proved by comparing two
  solutions.

## Scope and limitations / Not claimed

* The theorems are statements inside the LQ model. They do not claim that the LQ model, BED or
  EQD2 predicts clinical outcomes for any tissue, schedule or dose range.
* No α/β value is proved or recommended. The end-point and Jensen theorems take the interval
  [a, b] or the weights wᵢ as given; choosing them is outside the library. The back-calculation
  in `AlphaBetaFit.lean` takes the two iso-effective schedules as given; whether two schedules
  are in fact iso-effective is outside the library.
* "Safe side", "organ at risk / tumour", "favourable / unfavourable", "spares" and "worse / better" (hotspots) in the theorem
  names and docstrings refer only to which inequality is checked ("EQD2 ≤ L" or "EQD2 ≥ L") or to
  the direction of a BED change inside the model (for example, `hypofractionation_favourable_iff`
  means only that, at a fixed tumour BED, the organ-at-risk BED strictly decreases with the dose
  per fraction); no dose limit L is proposed and no schedule is recommended.
* The worked examples (for example 26 Gy/5 fractions versus 40 Gy/15 fractions, 60 Gy/20
  fractions, α/β = 1.5, 2, 3, 10) are arithmetic illustrations, not treatment recommendations
  and not claims about the outcome of any schedule.
* `convert_path_dependent` is a single counterexample, not a general statement about
  conversions with different α/β ratios.
* Not formalized: the time factor, incomplete repair, LQ-L and other high-dose models,
  tumour control or normal-tissue complication probability models, dose-volume effects beyond
  the voxel average of `Spatial.lean`, and any uncertainty model for α/β other than an interval or
  a finite weighted set of values.
* The proofs say nothing about how often the model assumptions hold in practice.

## Build

Requires [elan](https://github.com/leanprover/elan). Lean version 4.36.0 (`lean-toolchain`),
Mathlib tag `v4.36.0` (commit pinned in `lake-manifest.json`).

```
lake exe cache get   # downloads the prebuilt Mathlib files; do not build Mathlib from source
lake build
```

The build finishes without errors or warnings. The library
(definitions and theorems) is in the namespace `LQ` (use `open LQ`); the worked examples and
non-vacuity witnesses are in `LQ.Witnesses`. `import LQ` imports everything.

Axiom audit. `LQ/Axioms.lean` runs `#print axioms` exactly once on every theorem of the ten
main files (138 theorems: 18 in `Basic.lean`, 11 in `Conversion.lean`, 18 in `AlphaBeta.lean`,
27 in `Cumulative.lean`, 25 in `FixedFractions.lean`, 8 in `TherapeuticRatio.lean`, 6 in
`Summation.lean`, 3 in `Spatial.lean`, 13 in `Hotspot.lean`, 9 in `AlphaBetaFit.lean`, helper
lemmas included). Each uses
exactly `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Mathlib; this is
what the printed output shows. The audit checks the axioms that each declaration depends on, not
the tactics used: the audited declarations do not depend on `sorryAx` (which a `sorry` would add),
on the proof-specific auxiliary axiom that `native_decide` adds in Lean 4.36 (earlier Lean
versions used `Lean.ofReduceBool`), or on any other axiom outside the allowed three, and the
library declares no axioms of its own. The same file also walks through the Lean environment and makes the build fail if any
theorem or definition of the ten main modules or of `LQ.Witnesses` uses an axiom outside these
three (the check allows at most these three; it does not require all three), or if the number of
theorems is not 138 in the main modules and 39 in the witness module. Internal names and the
equation lemmas that Lean generates for definitions (`BED.eq_1`, …) are skipped. During the build
it prints

```
138 main theorems and 39 witness theorems checked: each uses at most propext, Classical.choice, Quot.sound
```

Files:

- `LQ/Basic.lean` — BED, EQD_r, EQD2 and their basic properties.
- `LQ/Conversion.lean` — iso-effective total doses and conversion between doses per fraction.
- `LQ/AlphaBeta.lean` — dependence of EQD2 on α/β: monotonicity, end-point theorems, bounds,
  convexity (d ≥ 2) or concavity (d ≤ 2) and Jensen's inequality.
- `LQ/Cumulative.lean` — summed EQD2 of several courses, recovery factors, uneven fractions.
- `LQ/Summation.lean` — summing physical doses and numbers of fractions of several courses before converting to EQD2 (one course of equal fractions).
- `LQ/Spatial.lean` — EQD2 of the mean dose versus mean EQD2 over voxels.
- `LQ/FixedFractions.lean` — converting an EQD2 limit to a fixed number of fractions.
- `LQ/TherapeuticRatio.lean` — when hypofractionation lowers the organ-at-risk BED at a fixed tumour BED.
- `LQ/Hotspot.lean` — hotspots and the threshold between two schedules.
- `LQ/AlphaBetaFit.lean` — back-calculating α/β from two iso-effective schedules, and how an
  error in the total dose affects it.
- `LQ/Axioms.lean` — the axiom audit described above.
- `LQ/Witnesses.lean` — 39 theorems: concrete values, and proofs that apply 24 of the 138 main
  theorems to them; the others are not individually applied in this file. Examples: 60 Gy in 20
  fractions: EQD2 = 75, 72, 65 Gy for α/β = 2, 3, 10; an EQD2 limit of 50 Gy converted to 5
  fractions: total dose about 27.0 Gy for α/β = 2 and 28.6 Gy for α/β = 3; 60 Gy in 30 fractions
  given as 15 × 2.2 Gy + 15 × 1.8 Gy: BED 0.4 Gy above 30 × 2 Gy for α/β = 3; 60 Gy/30 fractions
  + 30 Gy/10 fractions, α/β = 3: 96 Gy converted first, 94.5 Gy summed first; 26 Gy/5 fractions
  versus 40 Gy/15 fractions, α/β = 3: hotspot threshold 315/214 ≈ 1.47, so a 107 % hotspot has a
  lower BED with 26 Gy/5 fractions and a 150 % hotspot a higher one; 78 Gy/2-Gy fractions taken as
  iso-effective with 60 Gy/3-Gy fractions: α/β = 4/3 Gy, and 26/17 ≈ 1.53 Gy if the first total
  dose is taken as 77 Gy instead of 78 Gy (an error of 1 Gy in the iso-effective dose). These are checks on concrete
  examples only.
- `LQ.lean` — root module that imports all of the above.

## Background

The formulas themselves are standard radiobiology (see, for example, H. R. Withers, H. D. Thames
and L. J. Peters, "A new isoeffect curve for change in dose per fraction", *Radiotherapy and
Oncology* 1 (1983) 187–191; J. F. Fowler, "The linear-quadratic formula and progress in
fractionated radiotherapy", *British Journal of Radiology* 62 (1989) 679–694). The contribution
of this repository is their machine-checked derivation and the exact statements of when the
common shortcuts err and in which direction, not new formulas.

## Acknowledgement

Proofs and documentation were developed with the assistance of an AI model (Claude); every proof is machine-checked by Lean.

## Citation

Ogawa T. lq-model-lean: Machine-checked proofs on the arithmetic of the linear-quadratic model in
radiotherapy (version 1.0.0). Zenodo; 2026. https://doi.org/10.5281/zenodo.24781626

See also `CITATION.cff`.

## License

MIT; see `LICENSE`.
