import Batteries.Tactic.OpenPrivate
import InitialKinetic
import InitialProduct
import InitialProfileMeasure
import InitialSigns
import InitialLocalTemperature
import InitialProfile
import InitialShellLaw
import InitialProfileMode
import NonuniformInitial
import ExpectedNonuniformInitial

namespace H2Path.Model.ResearchQuestion
section
#check InitialComponent
#print axioms InitialComponent
#check initialIndex
#print axioms initialIndex
#check kineticShellState
#print axioms kineticShellState
#check kineticShell_energyAt
#print axioms kineticShell_energyAt
#check kineticDual_bound
#print axioms kineticDual_bound
#check kineticCoeff
#print axioms kineticCoeff
#check kineticShell_linearEval
#print axioms kineticShell_linearEval
#check kineticCoeff_sq_bound
#print axioms kineticCoeff_sq_bound
end
section
open private initialBox initialBox_mass from InitialProduct
#check initialFullLaw
#print axioms initialFullLaw
#check initialFullLaw_integral
#print axioms initialFullLaw_integral
#check initialBox
#print axioms initialBox
#check initialBox_mass
#print axioms initialBox_mass
#check initialFullLaw_fields
#print axioms initialFullLaw_fields
end
section
open private profile_half_sub from InitialProfileMeasure
#check initialProfileMeasure
#print axioms initialProfileMeasure
#check profile_half_sub
#print axioms profile_half_sub
#check initialProfile
#print axioms initialProfile
#check initialProfile_unit
#print axioms initialProfile_unit
#check initialProfile_left
#print axioms initialProfile_left
#check initialProfileCell
#print axioms initialProfileCell
#check initialProfileEnergy
#print axioms initialProfileEnergy
#check initialProfileEnergy_nonneg
#print axioms initialProfileEnergy_nonneg
#check initialProfileEnergy_le
#print axioms initialProfileEnergy_le
end
section
open private signAvg signAvg_add signAvg_mul signAvg_const signAvg_succ signLinear signLinear_cons signAvg_moments from InitialSigns
#check initialBit
#print axioms initialBit
#check initialBit_sq
#print axioms initialBit_sq
#check initialSignLaw
#print axioms initialSignLaw
#check initialSignLaw_probability
#print axioms initialSignLaw_probability
#check signAvg
#print axioms signAvg
#check signAvg_add
#print axioms signAvg_add
#check signAvg_mul
#print axioms signAvg_mul
#check signAvg_const
#print axioms signAvg_const
#check signAvg_succ
#print axioms signAvg_succ
#check signLinear
#print axioms signLinear
#check signLinear_cons
#print axioms signLinear_cons
#check signAvg_moments
#print axioms signAvg_moments
#check initialSign_fourth
#print axioms initialSign_fourth
end
section
open private temperatureCell_volume temperatureCell_unit temperatureCell_energy from InitialLocalTemperature
#check temperatureCell_volume
#print axioms temperatureCell_volume
#check temperatureCell_unit
#print axioms temperatureCell_unit
#check temperatureCell_energy
#print axioms temperatureCell_energy
#check initialProfileEnergy_le_three_halves
#print axioms initialProfileEnergy_le_three_halves
#check initialProfileEnergy_first
#print axioms initialProfileEnergy_first
#check initialProfileEnergy_last
#print axioms initialProfileEnergy_last
end
section
open private profileStep integrable_profileTerm profileStep_integral profileStep_floor profile_ae_unit profile_grid_tendsto from InitialProfile
#check initialProfile_ne_uniform
#print axioms initialProfile_ne_uniform
#check profileStep
#print axioms profileStep
#check integrable_profileTerm
#print axioms integrable_profileTerm
#check profileStep_integral
#print axioms profileStep_integral
#check profileStep_floor
#print axioms profileStep_floor
#check profile_ae_unit
#print axioms profile_ae_unit
#check initialProfileEnergy_sum
#print axioms initialProfileEnergy_sum
#check profile_grid_tendsto
#print axioms profile_grid_tendsto
#check initialProfile_mean
#print axioms initialProfile_mean
end
section
#check signedKineticState
#print axioms signedKineticState
#check signedKineticState_measurable
#print axioms signedKineticState_measurable
#check kineticSlowLaw
#print axioms kineticSlowLaw
#check kineticSlowLaw_integral
#print axioms kineticSlowLaw_integral
#check signedKinetic_energyAt
#print axioms signedKinetic_energyAt
#check kineticSlowLaw_shell
#print axioms kineticSlowLaw_shell
#check kineticLaw_formula
#print axioms kineticLaw_formula
#check kineticLaw_mean
#print axioms kineticLaw_mean
#check kineticLaw_var
#print axioms kineticLaw_var
#check kineticLaw_fourth
#print axioms kineticLaw_fourth
end
section
open private profile_sine_setIntegral from InitialProfileMode
#check profile_sine_setIntegral
#print axioms profile_sine_setIntegral
#check initialProfile_sine
#print axioms initialProfile_sine
#check initialProfile_heatMode
#print axioms initialProfile_heatMode
end
section
#check twoTemperatureLaws
#print axioms twoTemperatureLaws
#check twoTemperature_localEnergy
#print axioms twoTemperature_localEnergy
#check twoTemperature_fourth_bound
#print axioms twoTemperature_fourth_bound
#check twoTemperature_legalInitial
#print axioms twoTemperature_legalInitial
#check nonuniform_legalInitial_exists
#print axioms nonuniform_legalInitial_exists
end
section
end
#print legalInitial
#print fourthMoment
#check initialProfile_left
#check twoTemperature_legalInitial
#check nonuniform_legalInitial_exists
end H2Path.Model.ResearchQuestion
run_cmd do
  let env ← Lean.getEnv
  let wanted : List String := ["InitialKinetic", "InitialProduct", "InitialProfileMeasure", "InitialSigns", "InitialLocalTemperature", "InitialProfile", "InitialShellLaw", "InitialProfileMode", "NonuniformInitial", "ExpectedNonuniformInitial"]
  for mod in wanted do
    let some idx := env.getModuleIdx? (.str .anonymous mod) | throwError "module absent"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let axioms ← Lean.collectAxioms ci.name
      unless axioms.all (fun ax => ["propext","Quot.sound","Classical.choice"].contains ax.toString) do
        throwError "unexpected axiom in {ci.name}: {axioms}"
      let type ← Lean.Elab.Command.liftTermElabM do Lean.Meta.ppExpr ci.type
      let entry := Lean.Json.mkObj [("module", Lean.toJson mod), ("name", Lean.toJson ci.name.toString),
        ("type", Lean.toJson type.pretty), ("axioms", Lean.toJson (axioms.map (·.toString)))]
      Lean.logInfo ("INITIAL_KERNEL " ++ entry.compress)
