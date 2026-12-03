import Lean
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
import LQ.Witnesses

/-!
# Axiom audit

Every theorem of the ten main files is listed exactly once below (138 theorems:
18 in `Basic.lean`, 11 in `Conversion.lean`, 18 in `AlphaBeta.lean`, 27 in `Cumulative.lean`,
25 in `FixedFractions.lean`, 8 in `TherapeuticRatio.lean`, 6 in `Summation.lean`, 3 in
`Spatial.lean`, 13 in `Hotspot.lean` and 9 in `AlphaBetaFit.lean`). Each may depend only on
`propext`, `Classical.choice` and `Quot.sound`. Any other axiom is rejected: `sorryAx` (from an
unfinished proof), the auxiliary axiom that `native_decide` adds for each use (in Lean 4.36 it
asserts the evaluated result; older versions used `Lean.ofReduceBool`), `Lean.ofReduceBool`
itself, and any axiom declared by the library. These three are the standard axioms used
throughout Mathlib.

The check at the end of this file goes through the environment instead of this list: it collects
every declaration of the ten main modules and of `LQ.Witnesses` (skipping internal names and the
equation lemmas that Lean generates for definitions), and makes the build fail if any theorem or
definition uses another axiom, or if the number of theorems is not 138 in the main modules and 39
in the witness module. (The check allows at most these three axioms; it does not require every
declaration to use all three.)
-/

open LQ

/-! ## LQ/Basic.lean (18 theorems) -/
#print axioms BED_eq
#print axioms BED_eq_div
#print axioms EQD_eq
#print axioms EQD2_eq
#print axioms EQD2_eq_BED_div
#print axioms BED_eq_EQD2_mul
#print axioms EQD_self
#print axioms EQD2_two
#print axioms BED_eq_iff_EQD2_eq
#print axioms BED_le_iff_EQD2_le
#print axioms BED_add
#print axioms BED_smul
#print axioms EQD2_add
#print axioms EQD2_smul
#print axioms BED_strictMono_d
#print axioms EQD2_strictMono_d
#print axioms BED_pos
#print axioms EQD2_pos

/-! ## LQ/Conversion.lean (11 theorems) -/
#print axioms BED_isoD
#print axioms isoD_unique
#print axioms isoD_strictAntiOn
#print axioms BED_convert
#print axioms EQD2_eq_convert
#print axioms EQD_eq_convert
#print axioms convert_convert
#print axioms convert_trans
#print axioms convert_self
#print axioms BED_eq_iff_convert
#print axioms convert_path_dependent

/-! ## LQ/AlphaBeta.lean (18 theorems) -/
#print axioms EQD2_sub
#print axioms EQD2_antitoneOn
#print axioms EQD2_monotoneOn
#print axioms EQD2_strictAntiOn_iff
#print axioms EQD2_strictMonoOn_iff
#print axioms EQD2_const_iff
#print axioms forall_Icc_EQD2_le_iff_of_two_le
#print axioms forall_Icc_EQD2_le_iff_of_le_two
#print axioms forall_Icc_le_EQD2_iff_of_two_le
#print axioms forall_Icc_le_EQD2_iff_of_le_two
#print axioms EQD2_bounds_of_two_lt
#print axioms EQD2_bounds_of_lt_two
#print axioms one_div_two_add_convex_aux
#print axioms EQD2_eq_add
#print axioms EQD2_convexOn
#print axioms EQD2_concaveOn
#print axioms EQD2_at_mean_le_mean_EQD2
#print axioms mean_EQD2_le_EQD2_at_mean

/-! ## LQ/Cumulative.lean (27 theorems) -/
#print axioms totalEQD2_eq
#print axioms dirFactor_eq
#print axioms dirFactor_neg_iff
#print axioms dirFactor_pos_iff
#print axioms totalEQD2_sub
#print axioms totalEQD2_antitoneOn
#print axioms totalEQD2_monotoneOn
#print axioms totalEQD2_strictAntiOn_iff
#print axioms totalEQD2_strictMonoOn_iff
#print axioms totalEQD2_const_iff
#print axioms forall_Icc_totalEQD2_le_iff_of_nonpos
#print axioms forall_Icc_totalEQD2_le_iff_of_nonneg
#print axioms forall_Icc_le_totalEQD2_iff_of_nonpos
#print axioms forall_Icc_le_totalEQD2_iff_of_nonneg
#print axioms recovered_eq_totalEQD2
#print axioms dirFactor_recovered_nonpos
#print axioms remaining_strictMono
#print axioms fracBED_eq
#print axioms fracBED_const
#print axioms fracBED_union
#print axioms BED_mean_le_fracBED
#print axioms fracBED_eq_forall_iff
#print axioms sum_mul_sq_sub_eq
#print axioms sum_mul_sq_sub_wmean
#print axioms fracBED_sub_BED_mean
#print axioms fracBED_eq_BED_mean_iff
#print axioms fracBED_eq_BED_mean_iff_const

/-! ## LQ/FixedFractions.lean (25 theorems) -/
#print axioms EQD2_fixed_strictMonoOn
#print axioms allowedD_nonneg
#print axioms allowedD_spec'
#print axioms allowedD_spec
#print axioms allowedD_unique
#print axioms le_allowedD_iff
#print axioms allowedD_lt_iff
#print axioms lt_allowedD_iff
#print axioms allowedD_zero
#print axioms allowedD_pos
#print axioms two_lt_allowedD_iff
#print axioms allowedD_le_two_iff
#print axioms allowedD_eq_two_iff
#print axioms allowedD_strictMonoOn_L
#print axioms allowedD_strictAnti_n
#print axioms allowedTotal_strictMono_n
#print axioms allowedD_monotoneOn
#print axioms allowedD_antitoneOn
#print axioms allowedD_strictMonoOn
#print axioms allowedD_strictAntiOn
#print axioms allowedD_strictMonoOn_iff
#print axioms allowedD_strictAntiOn_iff
#print axioms allowedD_const_iff
#print axioms forall_Icc_le_allowedD_iff_of_two_n_le
#print axioms forall_Icc_le_allowedD_iff_of_le_two_n

/-! ## LQ/TherapeuticRatio.lean (8 theorems) -/
#print axioms oarBED_eq
#print axioms oarBED_sub
#print axioms oar_factor_pos
#print axioms oarBED_sub'
#print axioms oarBED_strictMonoOn_iff
#print axioms oarBED_strictAntiOn_iff
#print axioms hypofractionation_favourable_iff
#print axioms oarBED_const_iff

/-! ## LQ/Summation.lean (6 theorems) -/
#print axioms totalEQD2_sub_EQD2_sum
#print axioms EQD2_sum_le_totalEQD2
#print axioms EQD2_sum_eq_totalEQD2_iff
#print axioms EQD2_add_sub_lumped
#print axioms EQD2_lumped_le_add
#print axioms EQD2_lumped_eq_add_iff

/-! ## LQ/Spatial.lean (3 theorems) -/
#print axioms spatial_EQD2_sub
#print axioms EQD2_mean_dose_le
#print axioms EQD2_mean_dose_eq_iff

/-! ## LQ/Hotspot.lean (13 theorems) -/
#print axioms hotspot_BED_eq
#print axioms hotspot_BED_sub_mul
#print axioms hotspot_strictMonoOn_iff
#print axioms coldspot_strictAntiOn_iff
#print axioms hotspot_const_iff
#print axioms hotspot_BED_sub
#print axioms hotspot_BED_sub_threshold
#print axioms hotspot_BED_lt_iff_threshold_lt
#print axioms hotspot_BED_lt_iff_lt_threshold
#print axioms hotspot_BED_eq_iff_threshold
#print axioms one_lt_hotspotThreshold_iff
#print axioms hotspot_EQD2_lt_iff_threshold_lt
#print axioms hotspot_EQD2_eq_iff_threshold

/-! ## LQ/AlphaBetaFit.lean (9 theorems) -/
#print axioms BED_eq_iff_mul_sub
#print axioms alphaBetaFit_eq
#print axioms BED_eq_iff_alphaBetaFit
#print axioms BED_eq_iff_of_D_eq
#print axioms alphaBetaFit_pos_iff
#print axioms exists_pos_BED_eq_iff
#print axioms alphaBetaFit_sub
#print axioms abs_alphaBetaFit_sub_le
#print axioms le_abs_alphaBetaFit_sub

/-! ## Machine check over the whole environment -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checkModules (mods : List Name) : CommandElabM Nat := do
    let mut n : Nat := 0
    let mut bad : Array (Name × Array Name) := #[]
    for mod in mods do
      let some idx := env.getModuleIdx? mod | throwError m!"module {mod} not found"
      let some data := env.header.moduleData[idx.toNat]? | throwError m!"no data for {mod}"
      for name in data.constNames do
        if name.isInternal then continue
        -- equation lemmas generated for definitions (`BED.eq_1`, `BED.eq_def`, ...) are skipped
        let isEqn : Bool := match name with
          | .str p s => s.startsWith "eq_" && (env.find? p).any (fun c => c matches .defnInfo _)
          | _ => false
        if isEqn then continue
        let some info := env.find? name | continue
        let isThm := info matches .thmInfo _
        let isDef := info matches .defnInfo _
        if !(isThm || isDef) then continue
        if isThm then n := n + 1
        let axs ← liftCoreM (collectAxioms name)
        if axs.any (fun ax => !(allowed.contains ax)) then bad := bad.push (name, axs)
    if !bad.isEmpty then
      throwError m!"declarations with other axioms: {bad}"
    return n
  let nMain ← checkModules [`LQ.Basic, `LQ.Conversion, `LQ.AlphaBeta, `LQ.Cumulative,
    `LQ.FixedFractions, `LQ.TherapeuticRatio, `LQ.Summation, `LQ.Spatial, `LQ.Hotspot, `LQ.AlphaBetaFit]
  if nMain != 138 then
    throwError m!"expected 138 theorems in the main modules, found {nMain}"
  let nWit ← checkModules [`LQ.Witnesses]
  if nWit != 39 then
    throwError m!"expected 39 theorems in the witness module, found {nWit}"
  logInfo m!"{nMain} main theorems and {nWit} witness theorems checked: each uses at most propext, Classical.choice, Quot.sound"
