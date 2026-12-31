import Unified.ConvPair
import Unified.ConvObservation
import Unified.ConvSeparate

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {a : ℝ} {T : ℝ≥0} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {M : ℝ≥0 → Ω → Space}

/-- Equality in space-time L² and the corresponding representative on the physical window. -/
def Represents (T : ℝ≥0) (μ : FiniteMeasure ℝ) (u : Paths.Field Ω)
    (M : ℝ≥0 → Ω → Space) (ω : Ω) : Prop :=
  MemLp (field T u ω) 2 volume ∧
  field T u ω =ᵐ[volume] (init T μ + M T ω : Space) ∧
  (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) =ᵐ[Clock.spaceTime T]
    fun p => HeatStart.evolve μ p.1 p.2 + (M T ω) p

theorem represents (h : Paths.PathData P F a μ X u)
    (he : ∀ G : Mild.Source, ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      inner ℝ (test G) (init T μ + M T ω)) :
    ∀ᵐ ω ∂P, Represents T μ u M ω := by
  have hid : ∀ᵐ ω ∂P, field T u ω =ᵐ[volume] (init T μ + M T ω : Space) := by
    refine separate (f := field T u) (k := fun ω => ⇑(init T μ + M T ω : Space))
      ((field_integrable h).mono fun _ hw => (hw T).locallyIntegrable)
      (.of_forall fun _ => (Lp.memLp _).locallyIntegrable (by norm_num)) fun G => ?_
    filter_upwards [field_integrable h, he G] with ω hi hj
    rw [integral_field (hi T), hj, test_pair]
  filter_upwards [hid] with ω hw
  refine ⟨(Lp.memLp _).ae_eq hw.symm, hw, (field_ae hw).trans ?_⟩
  have add : (init T μ + M T ω : Space) =ᵐ[Clock.spaceTime T]
      (⇑(init T μ) + ⇑(M T ω)) := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (Lp.coeFn_add _ _)
  filter_upwards [add, init_ae T μ] with p hp hi
  rw [hp, Pi.add_apply, hi]
end Unified.Conv
