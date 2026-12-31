import Unified.Theory09.JumpLimit

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}


omit m in
theorem mark_pos (γ : ℝ) (u : Paths.Field Ω) (hf : ∀ y, 0 ≤ f y) (z : Ω × Point) :
    0 ≤ markField γ u f z.1 z.2 :=
  mul_nonneg (mul_nonneg (hf _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) (le_max_right ..)

theorem smooth_removal (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f)
    {φ d d₂ : ℝ → ℝ} {B : ℝ}
    (hd : ∀ x, HasDerivAt φ (d x) x) (h₂ : ∀ x, HasDerivAt d (d₂ x) x)
    (hb : ∀ x, ‖d x‖ ≤ B) (hc : ∀ x, ‖d₂ x‖ ≤ B) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ M ∈ ({D.N ω,intensity a} : Set (Measure Point)),
      removesBand a (fun z => markField γ u f z.1 z.2) ω (beforeMark X f ω)
        (secondError φ d) t M := by
  obtain ⟨_,I,hi,_⟩ := S.equation _ hf
  have hφ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hδ := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have hB := (norm_nonneg _).trans (hb 0)
  filter_upwards [cost_on_marks hi,S.paths.cadlag] with ω hw hx t M hM
  refine remove_error hi.predictable (beforeMark_meas hx hf)
    (by unfold Function.uncurry secondError; fun_prop)
    (fun p => smooth_cost hd h₂ hb hc _ _) ?_ (hw t M hM)
  intro n p
  exact (smooth_cost hd h₂ hb hc _ _).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (cost_finite _) (cost_mon ((canonical hi.predictable a).dom n (ω,p))))
      (by positivity))

theorem exp_removal (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f)
    (hn : ∀ x, 0 ≤ f x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ M ∈ ({D.N ω,intensity a} : Set (Measure Point)),
      removesBand a (fun z => markField γ u f z.1 z.2) ω (beforeMark X f ω) expError t M := by
  obtain ⟨_,I,hi,_⟩ := S.equation _ hf
  filter_upwards [cost_on_marks hi,S.paths.cadlag] with ω hw hx t M hM
  have hpos (p) : 0 ≤ beforeMark X f ω p := integral_nonneg hn
  refine remove_error hi.predictable (beforeMark_meas hx hf)
    (by unfold Function.uncurry expError psi; fun_prop)
    (fun p => expError_cost (hpos p) (mark_pos γ u hn (ω,p))) ?_ (hw t M hM)
  intro n p
  exact (expError_cost (hpos p) (approx_nonneg a (mark_pos γ u hn) n (ω,p))).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (cost_finite _)
      (cost_mon ((canonical hi.predictable a).dom n (ω,p)))) zero_le_one)

def doubleStop (a : Index) (v : Ω × Point → ℝ) (X : Paths.Process Ω)
    (T : ℝ≥0) (L n : ℕ) (ω : Ω) :=
  min (Clock.massStop (fun t => X t ω) T L) (costStop a v n ω)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem stopped_exponential (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f)
    (hn : ∀ x, 0 ≤ f x) (T : ℝ≥0) (L n : ℕ) :
    let v := fun z : Ω × Point => markField γ u f z.1 z.2
    let τ := doubleStop a v X T L n
    ∃ I, Compensated D v I ∧ IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
      Martingale (fun t ω => Laplace.density a v I (min (τ ω) t) ω) F P ∧
      ∀ᵐ ω ∂P, ∀ t, Real.exp (-Gaussian.pair (X (min (τ ω) t) ω) f) =
        Real.exp (-projectionBase μ X τ f t ω + area a v (min (τ ω) t) ω) *
          Laplace.density a v I (min (τ ω) t) ω := by
  intro v τ
  obtain ⟨_,I,hi,he⟩ := S.equation _ hf
  have ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := by
    simp only [τ,doubleStop,WithTop.coe_min]
    exact (Clock.massStop_isStoppingTime S.paths.adapted S.paths.cadlag T L).min
      (costStop_stop hi.predictable a n)
  have hb (ω : Ω) : spent a v ω (τ ω) ≤ n :=
    (spent_mono a v ω (min_le_right ..)).trans (costStop_bound a v n ω)
  refine ⟨I,hi,ht,(hi.laplace_stopped (mark_pos γ u hn) ht (ENNReal.natCast_ne_top n)
    (ae_of_all _ hb)).1,?_⟩
  filter_upwards [he] with ω hw t
  rw [(hw _).2.2.2,Laplace.density,← Real.exp_add,projectionBase]
  congr 1
  ring

end Unified.Theory09
