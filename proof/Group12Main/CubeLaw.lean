import Group12Main.Profiles
import Group12Main.Bumps
import Group12Main.FiniteMeans
import Mathlib.MeasureTheory.Measure.Prokhorov
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}


open SHEUnified.Group11
open scoped BoundedContinuousFunction
variable {I : Type} [Fintype I] {T : ℝ≥0}

def cubePoint (g : I → Resolve.Probe) (x : FM) : Resolve.Cube I :=
  fun i => ⟨(g i).test x, (g i).positive x, (g i).bound x⟩

lemma cube_meas (g : I → Resolve.Probe) : Measurable (cubePoint g) :=
  measurable_pi_iff.mpr fun i => (g i).measurable.subtype_mk

theorem monomial_read (g : I → Resolve.Probe) (hg : ∀ i, Discount.Bound (g i))
    (l : List I) :
    ∃ f : Resolve.Probe, Discount.Bound f ∧
      ∀ μ : FM, Resolve.monomial l (cubePoint g μ) = f.test μ := by
  induction l with
  | nil =>
    refine ⟨Resolve.Probe.zero,⟨0,fun x y => ?_⟩,fun μ => ?_⟩
    · change ‖(0:ℝ)-0‖ ≤ 0 * ‖y-x‖
      simp
    change (1:ℝ) = Real.exp (-(∫ _x, (0:ℝ) ∂μ.toMeasure))
    simp
  | cons i l ih =>
    obtain ⟨f,b,e⟩ := ih
    let h : Resolve.Probe :=
      ⟨(g i).f + f.f, fun x => add_nonneg ((g i).pos x) (f.pos x),
       (g i).int.add f.int⟩
    have ai : normBound (g i).f := hg i
    refine ⟨h,ai.sum b,fun μ => ?_⟩
    change (g i).test μ * Resolve.monomial l (cubePoint g μ) =
      Real.exp (-(∫ x, (g i).f x + f.f x ∂μ.toMeasure))
    rw [e,integral_add ((g i).f.integrable _) (f.f.integrable _),neg_add,Real.exp_add] <;> rfl

/-- All mixed moments of a finite cube are continuous. The existing
    cube uniqueness theorem upgrades this to the weak topology. -/
lemma cube_embedding (I : Type) [Fintype I] :
    Topology.IsClosedEmbedding (fun p : ProbabilityMeasure (Resolve.Cube I) =>
      fun l : List I => ∫ v, Resolve.monomial l v ∂p) := by
  have c : Continuous (fun p : ProbabilityMeasure (Resolve.Cube I) =>
      fun l : List I => ∫ v, Resolve.monomial l v ∂p) :=
    continuous_pi fun l => ProbabilityMeasure.continuous_integral_of_compactSpace (Resolve.monomial l)
  exact c.isClosedEmbedding fun _ _ h => ProbabilityMeasure.toMeasure_injective
    (Resolve.cube_ext (fun l => congrFun h l))

set_option maxHeartbeats 280000 in
theorem cube_means (a : actualLaw.{0} K α γ) (ht : 0 < T) (g : I → Resolve.Probe)
    (hg : ∀ i, Discount.Bound (g i))
    {x : ℕ → FM} {y : FM} (tx : Tendsto x atTop (𝓝 y)) :
    ∀ f : Resolve.Cube I → ℝ, Continuous f →
      Tendsto (fun n => ∫ μ, f (cubePoint g μ) ∂K T (x n)) atTop
        (𝓝 (∫ μ, f (cubePoint g μ) ∂K T y)) := by
  letI := (facts a).markov T
  let z := cubePoint g
  have mz : Measurable z := cube_meas _
  let p (μ : FM) : ProbabilityMeasure (Resolve.Cube I) :=
    ⟨(K T μ).map z,(Measure.isProbabilityMeasure_map_iff mz.aemeasurable).mpr inferInstance⟩
  have eq (F : Resolve.Cube I → ℝ) (c : Continuous F) (μ : FM) :
      (∫ v, F v ∂p μ) = ∫ u, F (cubePoint g u) ∂K T μ :=
    integral_map mz.aemeasurable c.aestronglyMeasurable
  have conv : Tendsto (fun n => p (x n)) atTop (𝓝 (p y)) := by
    apply (cube_embedding I).tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro l
    obtain ⟨f,b,e⟩ := monomial_read g hg l
    have c : Continuous (fun u => f.result (K T u)) := by
      have h : Continuous (fun u => f.result (K (T:ℝ).toNNReal u)) := by
        rcases a with ⟨h,rfl,rfl,_⟩ | ⟨j,h,rfl,rfl,_⟩
        · exact Discount.white_lipschitz h (NNReal.coe_pos.mpr ht) _ b
        · exact Discount.jump_lipschitz (a := j) h (NNReal.coe_pos.mpr ht) _ b
      simpa only [Real.toNNReal_coe] using h
    have re (u : FM) : (∫ v, Resolve.monomial l v ∂p u) = f.result (K T u) := by
      refine (eq _ (Resolve.monomial l).continuous u).trans ?_
      exact integral_congr_ae (ae_of_all _ e)
    simp only [Function.comp_apply,re]
    exact (c.tendsto y).comp tx
  intro f cf
  have tf := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace cf conv
  simp_rw [eq f cf] at tf
  exact tf

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.cube_meas
#print axioms SHEUnified.Group12.Slice.cube_meas
#check SHEUnified.Group12.Slice.monomial_read
#print axioms SHEUnified.Group12.Slice.monomial_read
#check SHEUnified.Group12.Slice.cube_embedding
#print axioms SHEUnified.Group12.Slice.cube_embedding
#check SHEUnified.Group12.Slice.cube_means
#print axioms SHEUnified.Group12.Slice.cube_means
