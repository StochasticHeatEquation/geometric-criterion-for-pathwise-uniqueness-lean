import Unified.L15Boundary.Dimension
import Unified.Theory15.WeakPastDetectionHits
import Group12.Assembly

/-! Read L14's paper witness in the geometry API. The wide weight comes
from the same all-ratio witness. The unit-window estimate is the L10
theorem for its actual kernel, including the empty box case. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    {K : Law} {Φ : FM → ℝ} {α γ k T ρ A D θ M b : ℝ}

open Unified.Theory14

variable {G : Measure ℝ → ℝ}

theorem law_of_paper (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{v} α γ K ρ Φ G) :
    Local17.Physical.actualLaw.{v} K α γ := by
  obtain ⟨J,hj⟩ := law_of_range.{v} ha.1 ha.2 hg.1 hg.2
  exact (w.2.1 J hj) ▸ hj

set_option maxHeartbeats 2500000 in
theorem spectrum_of_paper (w : Group12.PaperWitness.{v} α γ K ρ Φ G) :
    Spectrum K (scaling α γ) ρ Φ := by
  obtain ⟨actual,_,_,common,_,dy,_,_,prices⟩ := w
  obtain ⟨hr,mf,hz,dom,_,boxes,eig,⟨D,_,hold⟩,_,_,test,⟨M,hM,drift⟩,_⟩ := common
  obtain ⟨C,_,est⟩ := Theory15.geometry_hit_estimates actual
  refine ⟨hr,mf,hz,dom,⟨D,1/8,by norm_num,hold⟩,boxes,⟨C,est⟩,
    fun b hb le => eig b ⟨hb,le⟩,?_,?_,?_⟩
  · intro d hd p hp up
    obtain ⟨B,_,price⟩ := prices d hd
    refine ⟨B,fun s hs us ν => ?_⟩
    exact price p ⟨hp,up⟩ 8 ⟨by norm_num,le_rfl⟩ s ⟨hs,us⟩ ν
  · exact ⟨1/1024,M,by norm_num,by norm_num,⟨10,dy⟩,hM,fun ν hn => drift ν hn⟩
  · obtain ⟨c,A,hc,hA,h⟩ := test
    exact ⟨c,A,hc,hA,fun b hb le => h b ⟨hb,le⟩⟩

end SHEUnified.BoundaryFive
