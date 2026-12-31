import Unified.Theory09.VectorPathwise

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ} {B : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}
variable {b : ι → ℝ → ℝ}
open Laplace

def bandCurrent (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ) (n : ℕ)
    (ω : Ω) (p : Point) (i : ι) := bandProjection D μ X θ γ u (b i) n p.1 ω

theorem band_atoms (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (hb : ∀ i, Gaussian.IsTest (b i)) :
    ∀ᵐ ω ∂P, ∀ n, ∀ᵐ p ∂D.N ω,
      bandCurrent D μ X θ γ u b n ω p =
        pastBand D μ X θ γ u b n ω p + markBand a θ γ u b n (ω,p) := by
  filter_upwards [sample_simple D,ae_all_iff.mpr fun n => ae_all_iff.mpr fun i =>
    band_sections D (bandTest_simple S hθ (hb i) n)] with ω hs hu n
  filter_upwards [ae_all_iff.mpr fun i => raw_jump_ae hs (hu n i).1 (hu n i).2] with p hp
  funext i
  simp only [bandCurrent,bandProjection,projectionBase,Pi.add_apply,pastBand,bandRead,
    mixedPast,halfDrift,prefix_heat_window,integral_const_mul,markBand]
  rw [← hp i,MarkedPRM.value]
  abel

variable [F.IsComplete P] [F.IsRightContinuous]

theorem atomError_ae (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i)) :
    ∀ᵐ ω ∂P, ∀ φ : (ι → ℝ) → ℝ, atomError X b φ ω =ᵐ[D.N ω] markError X γ u b φ ω := by
  filter_upwards [joint_atoms S hb,D.unit_atoms] with ω hx hu φ
  filter_upwards [hu] with p hp
  rw [atomError,hx p (one_pos.trans_le hp).ne',add_sub_cancel_left]
  rfl

theorem vector_remove_actual (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hb : ∀ i, Gaussian.IsTest (b i)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ t ≤ θ ω,
      ∀ (φ : (ι → ℝ) → ℝ) (B : ℝ), BoundedDerivatives φ B →
      let Y := fun n => bandError D μ X θ γ u b φ (j n) ω
      errorConvergence (D.N ω) t Y (atomError X b φ ω) ∧
      errorConvergence (intensity a) t Y (markError X γ u b φ ω) := by
  obtain ⟨j,hj,h⟩ := vector_remove S hθ ht hb
  refine ⟨j,hj,?_⟩
  filter_upwards [h,atomError_ae S hb] with ω hw he t hτ φ B hφ Y
  obtain ⟨hi,hY,hl⟩ := hw t hτ (D.N ω) (by simp) φ B hφ
  have eq : atomError X b φ ω =ᵐ[(D.N ω).restrict (before t)] markError X γ u b φ ω :=
    ae_restrict_of_ae (he φ)
  refine ⟨⟨hi.congr_fun_ae eq.symm,hY,hl.congr' (.of_forall fun n => ?_)⟩,
    hw t hτ (intensity a) (by simp) φ B hφ⟩
  apply integral_congr_ae
  filter_upwards [eq] with p hp
  simp only [hp,Y]

end Unified.Theory09
