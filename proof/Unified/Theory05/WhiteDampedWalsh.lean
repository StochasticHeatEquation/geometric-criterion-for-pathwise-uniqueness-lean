import Unified.Local16.HeatSemigroup
import Unified.ConvMild
import Unified.ConvWalsh

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal InnerProductSpace BoundedContinuousFunction
open Unified.Local16
namespace Damped

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ →ᵇ ℝ} {γ N r : ℝ} {δ T : ℝ≥0}

def input (r : ℝ) (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) : Space :=
  Real.exp (-r * (s:ℝ)) • integrand T γ u s ω y

omit m in
theorem input_eq (hT : (T:ℝ) ≤ 1) (hr : 0 ≤ r) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    input r T γ u s ω y = Volterra.transport hT hr (integrand T γ u s ω y) := by
  rw [input,integrand,map_smul,Volterra.transport_atom,smul_comm]

theorem pred (hT : (T:ℝ) ≤ 1) (hr : 0 ≤ r) (hu : Paths.PredictableField F.predictable u)
    (γ : ℝ) : Tail.Pred F (input r T γ u) := by
  have he : input r T γ u = fun s ω y =>
      Volterra.transport hT hr (integrand T γ u s ω y) :=
    funext fun s => funext fun ω => funext fun y => input_eq hT hr s ω y
  rw [he]
  exact (integrand_pred hu T γ).comp (Volterra.transport hT hr).continuous.measurable

theorem finite (hr : 0 ≤ r) (h : ∀ᵐ ω ∂Q, Tail.clock 2 0 T (integrand T γ u) ω ≠ ∞) :
    ∀ᵐ ω ∂Q, Tail.clock 2 0 T (input r T γ u) ω ≠ ∞ := by
  have hb (s : ℝ≥0) (ω : Ω) (y : ℝ) :
      ‖input r T γ u s ω y‖ ≤ ‖integrand T γ u s ω y‖ := by
    rw [input,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) s.2))
  filter_upwards [h] with ω hw
  exact ne_top_of_le_ne_top hw (Tail.clock_mono (by norm_num) hb 0 T ω)

variable [IsProbabilityMeasure Q] [F.IsRightContinuous] [F.IsComplete Q]
  {V : WhiteNoise Q F}

theorem equal_scalar (V : WhiteNoise Q F) {H G : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H) (hl : LocallySquareIntegrable Q H)
    (gp : PredictableField F G) (gl : LocallySquareIntegrable Q G) (he : H = G) :
    localIntegral V hp hl = localIntegral V gp gl := by
  subst G
  rfl

/-- The adjoint moves a deterministic operator into a scalar test.
Both scalarizations have the same square-root-of-two normalization. -/
theorem through (hT : (T:ℝ) ≤ 1) (hr : 0 ≤ r) {hu : Paths.PredictableField F.predictable u}
    {hf : ∀ᵐ ω ∂Q, Tail.clock 2 0 T (integrand T γ u) ω ≠ ∞}
    {J L : ℝ≥0 → Ω → Space} (hj : Tail.Walsh V basis (integrand_pred hu T γ) hf J)
    (hl : Tail.Walsh V basis (pred hT hr hu γ) (finite hr hf) L) :
    ∀ᵐ ω ∂Q, ∀ t, L t ω = Volterra.transport hT hr (J t ω) := by
  let R := Volterra.transport hT hr
  have hd (i : indices) : ∀ᵐ ω ∂Q, ∀ t, ⟪basis i,L t ω⟫_ℝ = ⟪basis i,R (J t ω)⟫_ℝ := by
    obtain ⟨ph,lh,hh⟩ := hj.scalarize (ContinuousLinearMap.adjoint R (basis i))
    obtain ⟨pg,lg,hg⟩ := hl.scalarize (basis i)
    have he := equal_scalar V ph lh pg lg (by
      funext s ω y
      rw [ContinuousLinearMap.adjoint_inner_left]
      by_cases hs : s ∈ Ioc 0 T <;> simp [Tail.window,hs,input_eq hT hr,R])
    filter_upwards [hh,hg] with ω h₁ h₂ t
    rw [← ContinuousLinearMap.adjoint_inner_left,h₁,h₂,he]
  filter_upwards [ae_all_iff.mpr hd] with ω hw t
  apply basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hw i t

end Damped
end Theory05.Walsh.Shift
