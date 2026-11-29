import MeanResponse
import NonuniformInitial
import CitationScope
import ZaitsevMomentExample

namespace H2Path.Model
open ResearchQuestion

example : ReferenceHydroTheorem := referenceHydroTheorem_proved
example : oneSiteSkeletonApprox → OriginalSupply := originalSupply_of_skeleton
example : oneSiteSkeletonApprox → catDynamicLLNTarget := cat_lln_of_skeleton
#check @referenceHydroTheorem_proved
#check @originalSupply_of_skeleton
#check @cat_lln_of_skeleton
#check @nonuniform_legalInitial_exists
#print ReferenceHydroTheorem
#print ReferenceHydroInputs
#print OriginalSupply
#print oneSiteSkeletonApprox
#print catDynamicLLNTarget
#print legalInitial
#print axioms ResearchQuestion.referenceHydroTheorem_proved
#print axioms ResearchQuestion.originalSupply_of_skeleton
#print axioms ResearchQuestion.cat_lln_of_skeleton
#print axioms ResearchQuestion.nonuniform_legalInitial_exists
end H2Path.Model
