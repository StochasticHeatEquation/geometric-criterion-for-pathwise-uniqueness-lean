import Unified.Local19.BoxEnvelope
import Unified.Local19.AmplitudeIntegral
import Unified.Local19.RealMoments
import Unified.Local19.ParameterTable
import Unified.Local19.Rodrigues
import Unified.Local19.Normalize
import Unified.Local19.LegendreInput
import Unified.Local19.TransformTable
import Unified.Local19.Gauss
import Unified.Local19.Split
import Unified.Local19.Tails
import Unified.Local19.Integrand
import Unified.Local19.ComplexKernel
import Unified.Local19.Physical
import Unified.Local19.Assembly
import Unified.Local19.Contract
import Unified.Local19.Tensor
import Unified.Local19.Rule
import Unified.Local19.Linked
import Unified.Local19.Applications
import Lean.Util.CollectAxioms

/-! Kernel dependencies and exact public statements for the local branch. -/

open Unified.Local19

#check DiscBound
#check cauchy_openDisc
#check DiscBound.interior_estimate
#check iterated_rolle
#check interpolation_remainder
#check node_strictMono
#check nodal_degree_monic
#check cardinal_identity
#check cert_chebyshev_norm
#check cert_chebyshev_error
#check Panel.cert_chebyshev

#print axioms cauchy_openDisc
#print axioms DiscBound.interior_estimate
#print axioms iterated_rolle
#print axioms interpolation_remainder
#print axioms node_strictMono
#print axioms nodal_degree_monic
#print axioms nodal_bound
#print axioms cardinal_identity
#print axioms interpolant_unique
#print axioms cert_chebyshev_norm
#print axioms cert_chebyshev_error
#print axioms Panel.cert_chebyshev
#print axioms Panel.fit_with_error

#check parameter_error
#check global_table_contraction
#print axioms parameter_error
#print axioms global_table_contraction

#check amplitude_error
#check positive_panel_envelope
#check zero_panel_envelope
#print axioms amplitude_error
#print axioms amplitude_error_strict
#print axioms amplitude_error_zero
#print axioms positive_panel_envelope
#print axioms zero_panel_envelope

#check row_l1
#check shifted_weighted_error
#print axioms row_l1
#print axioms shifted_weighted_error
#check AxisData.disc
#check Transform.error
#check BoxComponent.certified_envelope
#print axioms AxisData.disc
#print axioms Transform.error
#print axioms BoxComponent.certified_envelope

#check shifted_table
#print axioms shifted_table
#check denominator_projection
#print axioms denominator_projection
#check shiftC_analytic
#print axioms shiftC_analytic
#check shiftC_strip
#print axioms shiftC_strip
#check shift_unit_disc
#print axioms shift_unit_disc
#check shift_dyadic_disc
#print axioms shift_dyadic_disc
#check shift_large_disc
#print axioms shift_large_disc
#check shift_unit_error
#print axioms shift_unit_error
#check kernel_cube
#print axioms kernel_cube
#check Rule19.small_abs
#print axioms Rule19.small_abs
#check Rule19.weighted_shift_error
#print axioms Rule19.weighted_shift_error

#check dot_enclosure
#print axioms dot_enclosure
#check round_outward
#print axioms round_outward
#check table_guard
#print axioms table_guard
#check table_nodal
#print axioms table_nodal
#check serial_injective
#print axioms serial_injective
#check BlockOne.sign_negative
#print axioms BlockOne.sign_negative
#check TestedTable.shared
#print axioms TestedTable.shared

#check Panel.cardinal_row
#print axioms Panel.cardinal_row
#check Rule19.first_sum
#print axioms Rule19.first_sum
#check Rule19.discrete_error
#print axioms Rule19.discrete_error

#check Rule19.Inputs.encloses
#print axioms Rule19.Inputs.encloses
#check Rule19.Assembly.tested
#print axioms Rule19.Assembly.tested
#check Rule19.Assembly.shared
#print axioms Rule19.Assembly.shared

#check edge_rule
#print axioms edge_rule
#check amplitude_mem
#print axioms amplitude_mem
#check total_budget
#print axioms total_budget
#check Rule19.quadrature_error
#print axioms Rule19.quadrature_error
#check Rule19.Assembly.integralTable
#print axioms Rule19.Assembly.integralTable

#check kernelC_real
#print axioms kernelC_real
#check kernelC_analytic
#print axioms kernelC_analytic
#check kernelC_far
#print axioms kernelC_far
#check kernelC_near
#print axioms kernelC_near

#check kernel_disc
#print axioms kernel_disc
#check integrand_power
#print axioms integrand_power
#check integrand_large
#print axioms integrand_large

#check shifted_le_one
#print axioms shifted_le_one
#check kernel_near_zero
#print axioms kernel_near_zero
#check kernel_at_infinity
#print axioms kernel_at_infinity
#check small_tail
#print axioms small_tail
#check large_tail
#print axioms large_tail

#check integrand_integrable
#print axioms integrand_integrable
#check remainder_sub
#print axioms remainder_sub
#check telescoping_dyadic
#print axioms telescoping_dyadic
#check Rule19.telescoping_last
#print axioms Rule19.telescoping_last

#check Rule19.GaussBound
#print axioms Rule19.GaussBound
#check Rule19.direct_error
#print axioms Rule19.direct_error
#check Rule19.full_error
#print axioms Rule19.full_error
#check Rule19.Assembly.fromGauss
#print axioms Rule19.Assembly.fromGauss

#check polyTransform_eq
#print axioms polyTransform_eq
#check Rule19.Assembly.cert_table
#print axioms Rule19.Assembly.cert_table
#check Rule19.Assembly.transform
#print axioms Rule19.Assembly.transform

#check hermite_fit
#print axioms hermite_fit
#check double_rolle
#print axioms double_rolle
#check hermite_remainder
#print axioms hermite_remainder
#check hermite_integral
#print axioms hermite_integral
#check hermite_gauss
#print axioms hermite_gauss
#check Rule19.PolynomialRule.gauss
#print axioms Rule19.PolynomialRule.gauss
#check Rule19.PolynomialRule.quadrature
#print axioms Rule19.PolynomialRule.quadrature

#check nodal_integral_nonpos
#print axioms nodal_integral_nonpos
#check square_from_moments
#print axioms square_from_moments
#check Rule19.Normalized.affine
#print axioms Rule19.Normalized.affine
#check Rule19.Normalized.gauss
#print axioms Rule19.Normalized.gauss

#check Legendre19.positive
#print axioms Legendre19.positive
#check Legendre19.mass
#print axioms Legendre19.mass
#check Legendre19.cert_quadrature
#print axioms Legendre19.cert_quadrature
#check Legendre19.table_entry
#print axioms Legendre19.table_entry

#check x_denominator_margin
#print axioms x_denominator_margin
#check beta_denominator_margin
#print axioms beta_denominator_margin
#check SafeParameters.log_margin
#print axioms SafeParameters.log_margin
#check inverse_margin
#print axioms inverse_margin
#check envelope_x
#print axioms envelope_x
#check envelope_beta
#print axioms envelope_beta
#check safe_x
#print axioms safe_x
#check safe_beta
#print axioms safe_beta
#check complex_majorant
#print axioms complex_majorant
#check paramBound_integrable
#print axioms paramBound_integrable
#check paramBound_mass
#print axioms paramBound_mass
#check dominated_analytic
#print axioms dominated_analytic
#check paramK_real
#print axioms paramK_real
#check paramK_analytic
#print axioms paramK_analytic
#check extension_bound
#print axioms extension_bound
#check transform_discs
#print axioms transform_discs
#check shiftedSum_eq
#print axioms shiftedSum_eq
#check cert_kernel_24
#print axioms cert_kernel_24
#check shifted_partition
#print axioms shifted_partition
#check shiftedSum_bound
#print axioms shiftedSum_bound
#check cert_kernel_discs
#print axioms cert_kernel_discs
#check polyTransform_discs
#print axioms polyTransform_discs
#check Legendre19.cert_table
#print axioms Legendre19.cert_table
#check Legendre19.transform
#print axioms Legendre19.transform

#check realBound_mass
#print axioms realBound_mass
#check real_majorant
#print axioms real_majorant
#check weighted_majorant
#print axioms weighted_majorant
#check cert_kernel_mass
#print axioms cert_kernel_mass
#check cert_kernel_weighted
#print axioms cert_kernel_weighted

#check amp_lower
#print axioms amp_lower
#check amp_upper
#print axioms amp_upper
#check AmpRegion.ratio
#print axioms AmpRegion.ratio
#check amp_panel
#print axioms amp_panel
#check ampSum_real
#print axioms ampSum_real
#check ampSum_bound
#print axioms ampSum_bound
#check integral_disc
#print axioms integral_disc
#check amp_disc
#print axioms amp_disc
#check polyTransform_amplitude
#print axioms polyTransform_amplitude
#check Legendre19.fullTransform
#print axioms Legendre19.fullTransform

#check controlPoly_degree
#print axioms controlPoly_degree
#check controlPoly_eval
#print axioms controlPoly_eval
#check controlPoly_bound
#print axioms controlPoly_bound
#check BoxRow.formula
#print axioms BoxRow.formula
#check BoxRow.discs
#print axioms BoxRow.discs
#check BoxRow.component
#print axioms BoxRow.component
#check BoxRow.cert_envelope
#print axioms BoxRow.cert_envelope

-- Check every imported declaration in this group, including auxiliary definitions.
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for mod in env.header.moduleNames do
    if (`Unified.Local19).isPrefixOf mod then
      let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
      for decl in env.header.moduleData[idx.toNat]!.constNames do
        for ax in (← Lean.collectAxioms decl) do
          unless #[``Classical.choice, ``propext, ``Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} used by {decl}"
        checked := checked + 1
  if checked == 0 then throwError "No local declarations found"
  logInfo m!"Checked {checked} declarations in Unified.Local19 transitively"
