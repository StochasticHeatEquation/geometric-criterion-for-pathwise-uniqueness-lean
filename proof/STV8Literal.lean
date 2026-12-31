import STV8Sites
import Unified.L15Boundary.LiteralReturn

/-! The L15 existential return statement and the literal physical rate
used by success transfer have exactly the same witnesses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

open SHEUnified.BoundaryFive (SomeReturn Power origin)
open SHEUnified.PairFive.Separate (SameDriver)
variable {α γ ρ : ℝ}

theorem return_iff : ReturnExponent.{z} α γ ρ ↔ SomeReturn.{z} α γ ρ := by
  constructor
  · rintro ⟨S,m,Q,ip,G,fc,rc,Y,u,sol,c,C,hc,he⟩
    have hp : Power Q G α γ origin Y u := by
      rcases sol with ⟨e,W,h⟩ | h
      · exact Or.inl ⟨W,e,h⟩
      · exact Or.inr h
    obtain ⟨ε,hε,estimate⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp he)
    let h₀ := min ε 1 / 2
    have pos : 0 < h₀ := by unfold h₀; positivity
    have small : h₀ < ε := by unfold h₀; linarith [min_le_left ε 1]
    have unit : h₀ < 1 := by unfold h₀; linarith [min_le_right ε 1]
    have hh (h : ℝ) (hpos : 0 < h) (le : h ≤ h₀) : dist h 0 < ε := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hpos]
      exact le.trans_lt small
    have est := estimate (hh h₀ pos le_rfl) pos
    have ord : c ≤ C := le_of_mul_le_mul_right (est.1.trans est.2) (Real.rpow_pos_of_pos pos ρ)
    exact ⟨S,m,Q,ip,G,rc,fc,Y,u,hp,c,C,h₀,hc,ord,pos,unit,
      fun h lo hi => estimate (hh h lo hi) lo⟩
  · rintro ⟨S,m,Q,ip,G,rc,fc,Y,u,sol,c,C,h₀,hc,_,hp,_,est⟩
    refine ⟨S,m,Q,ip,G,fc,rc,Y,u,?_,c,C,hc,?_⟩
    · rcases sol with ⟨W,e,h⟩ | h
      · exact Or.inl ⟨e,W,h⟩
      · exact Or.inr h
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hp).filter_mono nhdsWithin_le_nhds]
      with h h₁ h₂
    exact est h h₁ (show h < h₀ from h₂).le

universe t

theorem same_driver_at_dimension (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ret : SomeReturn.{z} α γ ρ)
    (strict : (3-α)/(α*(1-γ)) - 1 < 1 - 2*ρ)
    (growth : OrderedGrowth.{0,z} α γ ρ) (sites : PhysicalSites.{v,w} α γ ρ) :
    SameDriver.{t} α γ := by
  have hα := zero_lt_one.trans ha.1
  have hd : 0 < α-α*γ := sub_pos.mpr (mul_lt_of_lt_one_right hα hg.2)
  have he : (3-α)/(α*(1-γ)) = 2 * scaling α γ := by
    unfold scaling
    rw [show α*(1-γ) = α-α*γ by ring]
    field_simp
  exact same_driver_of_sites ha hg (return_iff.mpr ret) (by linarith only [he,strict])
    growth sites

end DS5.Success.V8
#print axioms DS5.Success.V8.return_iff
#print axioms DS5.Success.V8.same_driver_at_dimension
