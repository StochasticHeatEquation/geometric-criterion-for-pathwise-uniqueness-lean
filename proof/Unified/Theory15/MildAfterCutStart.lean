import Unified.Theory15.MildAfterCutSpace

/- Deterministic kernel statements, applicable pathwise to the random
   finite measure X r ω. No a priori density at the cut is used. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Local16.ClockRoot

variable {r T v : ℝ≥0}

theorem atom_integrable (r T : ℝ≥0) (ν : FiniteMeasure ℝ) :
    Integrable (atom r T r) (ν : Measure ℝ) := by
  have hi := Conv.atom_integrable T r ν
  exact hi.norm.mono' ((project_cont r T).comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (ae_of_all _ fun z => project_le r T (Conv.atom T r z))

def start (r T : ℝ≥0) (ν : FiniteMeasure ℝ) : E r T :=
  ∫ z, atom r T r z ∂(ν : Measure ℝ)

theorem start_pair (G : Mild.Source) (r T : ℝ≥0) (ν : FiniteMeasure ℝ) :
    inner ℝ (observe r T G) (start r T ν) =
      ∫ s in Ioc (r:ℝ) T, Gaussian.pair ν (shifted r G s) := by
  have hi : Integrable (Function.uncurry (shifted r G))
      ((volume.restrict (Ioc (r:ℝ) T)).prod (ν : Measure ℝ)) :=
    (integrable_const G.B).mono' (shifted_cont r G).aestronglyMeasurable
      (ae_of_all _ fun p => shifted_bound r G p.1 p.2)
  rw [start,← integral_inner (atom_integrable r T ν)]
  refine Eq.trans ?_ (integral_integral_swap hi).symm
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [atom_pair G (r:=r) le_rfl,Conv.atom_pair_integral]
  rfl

theorem start_ae (r T : ℝ≥0) (ν : FiniteMeasure ℝ) :
    start r T ν =ᵐ[slab r T]
      fun p => ∫ z, heatKernel (p.1-r) (p.2-z) ∂(ν : Measure ℝ) := by
  let V (z : ℝ × ℝ × ℝ) := heatKernel (z.2.1-r) (z.2.2-z.1)
  have hm : Measurable V := by
    unfold V heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const
      ((measurable_fst.comp measurable_snd).sub measurable_const)) ?_ measurable_const
    fun_prop
  have hv (z : ℝ) : (fun p => V (z,p)) =ᵐ[slab r T] atom r T r z := by
    refine EventuallyEq.trans ?_ (atom_ae r T r z).symm
    filter_upwards [ae_restrict_mem (measurable_region r T)] with p hp
    exact (ite_eq_left (show (r:ℝ) < p.1 ∧ p.1 < (T:ℝ) from hp.1)).symm
  exact (Parametric.integral_ae (atom_integrable r T ν) hm hv).symm

end Unified.Theory15.AfterCut
