import Unified.Local20.WeightedClock
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
Strong measurability in the output Hilbert space. This uses the actual
kernel representative, including the zero extension outside the slab.
-/

open MeasureTheory Set Filter Real SheTheorem TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Local20

scoped instance : MeasurableSpace Hilbert := borel Hilbert
scoped instance : BorelSpace Hilbert := ⟨rfl⟩
scoped instance : SecondCountableTopology Hilbert := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

private theorem measurable_of_dist {X : Type*} [MeasurableSpace X] {F : X → Hilbert}
    (hd : ∀ b : Hilbert, Measurable (fun a => dist (F a) b)) : Measurable F := by
  let S := {s : Set Hilbert | IsOpen s ∧ MeasurableSet (F ⁻¹' s)}
  have hS : IsTopologicalBasis S := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.1) ?_
    intro b u hbu hu
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hu b hbu
    exact ⟨Metric.ball b r, ⟨Metric.isOpen_ball, measurableSet_lt (hd b) measurable_const⟩,
      Metric.mem_ball_self hr, hs⟩
  refine measurable_of_isOpen fun s hs => ?_
  obtain ⟨t,ht,hc,he⟩ := hS.exists_countable_biUnion_of_isOpen hs
  rw [he]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hc fun u hu => (ht hu).2

private def representative (p q : ℝ × ℝ) : ℝ :=
  if p.1 ∈ Icc (0:ℝ) 1 then weightedKernel p.1 p.2 q else 0

private theorem representative_ae (p : ℝ × ℝ) :
    atom p =ᵐ[slab] representative p := by
  unfold representative
  by_cases hp : p.1 ∈ Icc (0:ℝ) 1
  · simp only [ite_eq_left hp]
    exact atom_ae hp
  · rw [atom, dite_eq_right hp]
    simp only [ite_eq_right hp]
    exact Lp.coeFn_zero ℝ 2 slab

private theorem measurable_rep : Measurable (Function.uncurry representative) := by
  unfold Function.uncurry representative
  refine Measurable.ite (measurable_fst.fst measurableSet_Icc) ?_ measurable_const
  exact (measurable_weight.comp measurable_snd).mul (measurable_heat.comp
    ((measurable_snd.fst.sub measurable_fst.fst).prodMk (measurable_snd.snd.sub measurable_fst.snd)))

theorem measurable_atom : Measurable atom := by
  refine measurable_of_dist fun b => ?_
  have hm := (measurable_rep.sub ((Lp.stronglyMeasurable b).measurable.comp measurable_snd)).pow_const
    (2 : ℕ)
  have he (p : ℝ × ℝ) : dist (atom p) b =
      √(∫ q, (representative p q - b q)^2 ∂slab) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (atom p) b, representative_ae p] with q hq eq
    simp only [hq, Pi.sub_apply, eq, Real.inner_apply, sq]
  simp_rw [he]
  exact Real.continuous_sqrt.measurable.comp
    (hm.stronglyMeasurable.integral_prod_right' (ν := slab)).measurable

theorem measurable_emission {f : Field} (hf : Measurable f) : Measurable (emission f) :=
  hf.smul measurable_atom

/-- Change closed time endpoints to the clock convention of Unified.Tail. -/
theorem slab_eq : slab = (volume.restrict (Ioc (0:ℝ) 1)).prod volume := by
  unfold slab slabTime
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

theorem emission_clock {f : Field} (hf : Measurable f) (a : ℝ) :
    eLpNorm' (emission f) a slab =
      (∫⁻ s in Ioc (0:ℝ) 1, ∫⁻ z : ℝ, ‖emission f (s,z)‖ₑ ^ a) ^ (1/a) := by
  unfold eLpNorm'
  apply congrArg (fun x : ℝ≥0∞ => x ^ (1/a))
  refine (congrArg (fun μ : Measure (ℝ × ℝ) => ∫⁻ p, ‖emission f p‖ₑ ^ a ∂μ) slab_eq).trans ?_
  exact lintegral_prod _ (((measurable_emission hf).eNorm.pow_const a).aemeasurable)

end Unified.Local20

#print axioms Unified.Local20.measurable_atom
#print axioms Unified.Local20.emission_clock
