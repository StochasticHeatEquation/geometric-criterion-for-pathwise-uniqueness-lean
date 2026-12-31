import STV8Witness28
import STV8Original
import GrowthOriginal19
import DS5V10Inputs

/-! Translate the physical estimate with the same initial measures,
the same scheme paths, and the original likelihood at time two. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open SHEClosed.Joint (scaling)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
set_option maxHeartbeats 1500000
universe v w z
variable {α γ ρ c C H q : ℝ}

theorem estimate28_of_dual (dual : L29Shape.DualStatement) :
    OrderedGrowthEstimate.{v,z} α γ ρ := by
  intro ha ret strict c C H ε hc hC hH he
  obtain ⟨U,δ,hU,hδ,small⟩ :=
    SHEUnified.DC30.Growth19.original_weak_dual.{v,z} dual ha.lower ha.upper
      ha.power ha.sub (from_return28 ha ret) strict hc hC hH he
  have mesh : Tendsto s atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨U,zero_lt_one.trans_le hU,?_⟩
  filter_upwards [mesh.eventually (gt_mem_nhds hδ)] with J hJ
  have dyadic : ((2:ℝ)^J)⁻¹ = s J := by simp [s]
  have run := small J
  rw [dyadic] at run
  obtain ⟨ξ₀,r,hξ₀,_,step⟩ := run (le_of_lt hJ)
  refine ⟨ξ₀,r,hξ₀,?_⟩
  intro Ω m P hP F hf hr D b x y X Y u p d π hξ hA hX hY order start
  obtain ⟨_,prob,law,lower,upper,integ,fourth,heat⟩ := start
  have cover : Icc (-r) r ⊆ b.A := by
    rcases ha.upper.eq_or_lt with eq | lt
    · rw [b.full eq]
      exact subset_univ _
    · exact hA lt
  have mom : (∫⁻ z, ENNReal.ofReal (z^4) ∂π) ≤ ENNReal.ofReal (C*(s J)^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal integ
      (ae_of_all _ fun z => show (0:ℝ) ≤ z^4 by positivity)]
    exact ENNReal.ofReal_le_ofReal fourth
  have out := step D b d π x y X Y u p hξ cover lower upper law mom
    (fun t ht => DS5.V10.heat_bound y (mul_pos (by norm_num) ((s_pos J).trans_le ht.1))
      (heat t ht)) hX hY order
  exact out.2.2

end DS5.Success.V8
