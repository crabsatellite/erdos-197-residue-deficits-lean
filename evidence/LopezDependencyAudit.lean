import Lean
import Lean.Util.FoldConsts
import Erdos197.Relation
import Erdos197Interval.Basic
import Erdos197Tower.Witness
open Lean Elab Command

run_cmd do
  let pairs : List (Name × Name) :=
    [ (`Erdos197Tower.witness, `Erdos197Interval.gadget_thm),
      (`ResidueDeficits.lopez_affine_window_witness, `Erdos197Tower.witness),
      (`ResidueDeficits.lopez_fixed_anchor_windows_finite, `ResidueDeficits.lopez_affine_window_witness),
      (`ResidueDeficits.lopez_rounded_affine_window, `ResidueDeficits.lopez_complete_class_rounding),
      (`ResidueDeficits.lopez_complete_class_after_fixed_anchors, `ResidueDeficits.lopez_fixed_anchor_windows_finite),
      (`ResidueDeficits.lopez_complete_class_after_fixed_anchors, `ResidueDeficits.lopez_rounded_affine_window),
      (`ResidueDeficits.lopez_complete_class_eventually_missing, `ResidueDeficits.lopez_complete_class_seed_anchors),
      (`ResidueDeficits.lopez_complete_class_eventually_missing, `ResidueDeficits.lopez_complete_class_after_fixed_anchors),
      (`ResidueDeficits.lopez_complete_class_closed_doubling, `ResidueDeficits.lopez_complete_class_eventually_missing),
      (`ResidueDeficits.lopez_complete_class_dyadic, `ResidueDeficits.lopez_complete_class_eventually_missing) ]
  let env ← getEnv
  for (consumer, producer) in pairs do
    let some ci := env.find? consumer | throwError "Missing theorem {consumer}"
    let some v := ci.value? (allowOpaque := true) | throwError "No exported proof body {consumer}"
    if !v.getUsedConstantsAsSet.contains producer then
      throwError "Missing direct occurrence: {consumer} -> {producer}"
    logInfo m!"DIRECT {consumer} -> {producer}"
