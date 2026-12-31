import L14Increment.Passage
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Passage
variable {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {B : Type} [MeasurableSpace B] [TopologicalSpace B] [TopologicalSpace.MetrizableSpace B]
  [BorelSpace B] [BorelSpace (B × ℝ)]
  {X : ℕ → Ξ → B} {Z : Ω → B} {Y : ℕ → Ξ → ℝ} {W : Ω → ℝ}

def cap (r : ℝ) : ℝ := min 1 (max 0 r)

theorem cap_mem (r : ℝ) : cap r ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem cap_eq {r : ℝ} (h : r ∈ Icc (0:ℝ) 1) : cap r = r := by
  rw [cap,max_eq_right h.1,min_eq_right h.2]

theorem continuous_cap : Continuous cap := continuous_const.min (continuous_const.max continuous_id)

variable {U : Type} [TopologicalSpace U] {f : B → U}

theorem tested (lim : TendstoInDistribution (fun n x => (X n x,Y n x)) atTop
      (fun ω => (Z ω,W ω)) (fun _ => Q) P)
    (hy : ∀ n, ∀ᵐ x ∂Q, Y n x ∈ Icc (0:ℝ) 1)
    (hw : ∀ᵐ ω ∂P, W ω ∈ Icc (0:ℝ) 1) (hf : Continuous f) (g : U →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, Y n x * g (f (X n x)) ∂Q) atTop
      (𝓝 (∫ ω, W ω * g (f (Z ω)) ∂P)) := by
  let h : C(B × ℝ, ℝ) := ⟨fun z => cap z.2 * g (f z.1),
    (continuous_cap.comp continuous_snd).mul (g.continuous.comp (hf.comp continuous_fst))⟩
  have bound (z : B × ℝ) : ‖h z‖ ≤ ‖g‖ := by
    change ‖cap z.2 * g (f z.1)‖ ≤ ‖g‖
    rw [norm_mul,Real.norm_of_nonneg (cap_mem _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cap_mem _).2).trans (g.norm_coe_le_norm _)
  let H : (B × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup h h.continuous ‖g‖ bound
  have e := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim.tendsto H
  simp only [Measure.coe_toProbabilityMeasure,
    integral_map (lim.forall_aemeasurable _) H.continuous.aestronglyMeasurable,
    integral_map lim.aemeasurable_limit H.continuous.aestronglyMeasurable] at e
  have eq : (∫ ω, H (Z ω,W ω) ∂P) = ∫ ω, W ω * g (f (Z ω)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hw] with ω hω
    exact congrArg (· * g (f (Z ω))) (cap_eq hω)
  rw [← eq]
  refine e.congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
  filter_upwards [hy n] with x hx
  exact congrArg (· * g (f (X n x))) (cap_eq hx)

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.cap_mem
#print axioms SHEUnified.L14Increment.Passage.cap_eq
#print axioms SHEUnified.L14Increment.Passage.continuous_cap
#print axioms SHEUnified.L14Increment.Passage.tested
