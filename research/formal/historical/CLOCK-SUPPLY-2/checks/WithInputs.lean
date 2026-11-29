import H2Analysis.FinalSupply

open H2Path.Model

example (hA : oneSiteSkeletonApprox) (hR : ReferenceHydroTheorem) : OriginalSupply :=
  original_supply_of_skeleton_and_reference hA hR

example (hA : oneSiteSkeletonApprox) (hR : ReferenceHydroTheorem) : catDynamicLLNTarget :=
  cat_dynamic_lln_conditional (original_supply_of_skeleton_and_reference hA hR)

