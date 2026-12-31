import Unified.Local16.HeatSemigroup
import Unified.Theory05.TiltedConvolutionMain

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal InnerProductSpace BoundedContinuousFunction
open Unified.Local16
namespace Damped

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ →ᵇ ℝ} {γ N r : ℝ} {δ T : ℝ≥0}

open _root_.Theory05.Walsh.Shift.Convolution

theorem source_paths (ha : Continuous A) (hs : HasCompactSupport A)
    (hu : Paths.PredictableField F.predictable u) (hg : γ ≤ 1) (N : ℝ)
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T γ u) ω ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (source T (force A u N T T ω)) volume := by
  let H := integrand T γ u
  have pw : Tail.Pred F (Tail.window 0 T H) := by
    have he : Tail.mask univ (Tail.window 0 T H) = Tail.window 0 T H := by
      funext s ω y
      simp [Tail.mask]
    rw [← he]
    exact (integrand_pred hu T γ).mask_window MeasurableSet.univ T
  have lw (t) : ∀ᵐ ω ∂P, Tail.energy (Tail.window 0 T H) t ω ≠ ∞ := by
    filter_upwards [hf] with ω hh
    rw [Tail.clock_two] at hh
    exact ne_top_of_le_ne_top hh (Tail.energy_window_le 0 T H t ω)
  have hi := Vector.product_paths pw lw (kernel_pred ha.measurable hu γ N T)
    (kernel_local P ha hs u hg N T)
  have hm : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioc 0 (T:ℝ)) :=
    measurableSet_Ioc.preimage measurable_fst
  have he : slab T = (volume : Measure (ℝ × ℝ)).restrict
      (Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)) := spaceTime_eq T
  filter_upwards [hi] with ω hw
  rw [source_eq (le_refl T) A u γ N ω,integrable_indicator_iff hm,IntegrableOn,← he]
  exact (hw T).smul (Real.sqrt 2)

/-- The same transport acts on a Bochner source by discounting its
emission time. This equality is in the full spacetime Hilbert space. -/
theorem transport_op (hT : (T:ℝ) ≤ 1) (hr : 0 ≤ r) {f : ℝ × ℝ → ℝ}
    (hm : Measurable f) (hz : ∀ q, ¬ 0 < q.1 → f q = 0)
    (hl : MemLp f 2 volume) (hi : Integrable (source T f) volume) :
    Volterra.transport hT hr (Volterra.op hT (hl.toLp _)) =
      Volterra.op hT (Volterra.discount hr (hl.toLp _)) := by
  let R := Volterra.transport hT hr
  let g := fun q => Volterra.factor r q * f q
  have he : ⇑(Volterra.discount hr (hl.toLp f)) =ᵐ[volume] g := by
    filter_upwards [Volterra.discount_ae hr (hl.toLp f),hl.coeFn_toLp] with p h₁ h₂
    rw [h₁,h₂]
  have hg := (Lp.memLp (Volterra.discount hr (hl.toLp f))).ae_eq he
  have hm' : Measurable g := (show Measurable (Volterra.factor r) by
    unfold Volterra.factor
    fun_prop).mul hm
  have hz' (q : ℝ × ℝ) (h : ¬ 0 < q.1) : g q = 0 := by simp [g,hz q h]
  have hsrc : (fun q => R (source T f q)) = source T g := by
    funext q
    simp only [R,source,g,map_smul,Volterra.transport_atom,smul_smul,Volterra.factor,
      Real.coe_toNNReal',max_comm,mul_comm]
  have hi' : Integrable (source T g) volume := by
    rw [← hsrc]
    exact R.integrable_comp hi
  have hv : Volterra.discount hr (hl.toLp f) = hg.toLp g :=
    Lp.ext (he.trans hg.coeFn_toLp.symm)
  rw [← integral_op hT hm hz hl hi,hv,← integral_op hT hm' hz' hg hi',
    ← (Volterra.transport hT hr).integral_comp_comm hi]
  exact congrArg (fun b : (ℝ × ℝ) → Space => ∫ q, b q) hsrc

end Damped
end Theory05.Walsh.Shift
