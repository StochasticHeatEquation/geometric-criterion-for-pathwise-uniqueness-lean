import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ThickenedIndicator
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group12.Slice

def normBound (g : ℝ → ℝ) := ∃ B : ℝ, ∀ x y : ℝ, ‖g y - g x‖ ≤ B * ‖y-x‖

lemma interval_lip {r : ℝ} (hr : 0 < r) (S : Set ℝ) :
    normBound (fun x : ℝ => (thickenedIndicator hr S x : ℝ)) := by
  refine ⟨(r.toNNReal⁻¹ : ℝ≥0),?_⟩
  intro x y
  rw [← dist_eq_norm,← dist_eq_norm]
  exact (lipschitzWith_thickenedIndicator hr S).dist_le_mul y x

lemma normBound.sum {f g : ℝ → ℝ} (hf : normBound f) (hg : normBound g) :
    normBound (fun x => f x + g x) := by
  obtain ⟨B,hb⟩ := hf
  obtain ⟨C,hc⟩ := hg
  refine ⟨B+C,fun x y => ?_⟩
  rw [show f y + g y - (f x + g x) = (f y - f x) + (g y - g x) by ring,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb x y) (hc x y))

theorem compact_pair_bound (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hc : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ μ ν ζ : Measure ℝ, IsFiniteMeasure μ → IsFiniteMeasure ν →
      IsFiniteMeasure ζ → μ ≤ ζ + ν → ν ≤ ζ + μ →
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ ‖f‖ * ζ.real (Icc (-R) R) := by
  obtain ⟨r,sub⟩ := hc.isBounded.subset_closedBall 0
  let R := |r|+1
  have pr : 0 < R := by unfold R; positivity
  refine ⟨R,pr,?_⟩
  intro μ ν ζ im iv iz u v
  have fi (M : Measure ℝ) [IsFiniteMeasure M] : Integrable f M :=
    .of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  have cmp (M N : Measure ℝ) [IsFiniteMeasure M] [IsFiniteMeasure N] (e : M ≤ ζ + N) :
      (∫ x, f x ∂M) - ∫ x, f x ∂N ≤ ∫ x, f x ∂ζ := by
    have h := integral_mono_measure e (ae_of_all _ hf) ((fi ζ).add_measure (fi N))
    rw [integral_add_measure (fi ζ) (fi N)] at h
    exact sub_le_iff_le_add.mpr h
  refine (abs_sub_le_iff.mpr ⟨cmp μ ν u,cmp ν μ v⟩).trans ?_
  have eq : (∫ x in Icc (-R) R, f x ∂ζ) = ∫ x, f x ∂ζ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra ne
    have h := sub (subset_tsupport f (Function.mem_support.mpr ne))
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at h
    exact hx (abs_le.mp (h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))))
  rw [← eq]
  refine (integral_mono (fi ζ).integrableOn (integrable_const ‖f‖)
    (fun x => (le_abs_self (f x)).trans (f.norm_coe_le_norm x))).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem recover_eventually {p : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ n in atTop, p (φ (ψ n))) :
    ∀ᶠ n in atTop, p n := by
  by_contra fail
  have inf : ∃ᶠ n in atTop, ¬p n := by
    intro nn
    exact fail (nn.mono fun _ h => not_not.mp h)
  obtain ⟨φ,mono,bad⟩ := extraction_of_frequently_atTop inf
  obtain ⟨ψ,_,good⟩ := h φ mono
  obtain ⟨n,hn⟩ := good.exists
  exact bad (ψ n) hn

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.interval_lip
#print axioms SHEUnified.Group12.Slice.interval_lip
#check SHEUnified.Group12.Slice.normBound.sum
#print axioms SHEUnified.Group12.Slice.normBound.sum
#check SHEUnified.Group12.Slice.compact_pair_bound
#print axioms SHEUnified.Group12.Slice.compact_pair_bound
#check SHEUnified.Group12.Slice.recover_eventually
#print axioms SHEUnified.Group12.Slice.recover_eventually
