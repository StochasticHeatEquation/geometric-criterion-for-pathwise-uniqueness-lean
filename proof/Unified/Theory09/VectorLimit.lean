import Unified.Theory09.VectorExpectation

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

variable [F.IsComplete P] [F.IsRightContinuous]

theorem bandError_compensation (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (h : BoundedDerivatives φ B) (k n : ℕ) :
    compensatedBill D (familyStop a γ u b θ k) (bandError D μ X θ γ u b φ n) := by
  obtain ⟨w,hw,he⟩ := bandError_pred S hb hθ h n
  refine bill_of_majorant D (familyStop_stopping S hb hθ k)
    (fun ω => (min_le_left ..).trans (ht ω)) hw he
    (C := ENNReal.ofReal (2*B)) ENNReal.ofReal_lt_top (γ := γ) (u := u) (b := b) ?_ ?_
  · intro ω p hp
    exact vectorError_eBound h _ _ (band_jump_control S hb θ ω p (hp.trans (min_le_left ..)) n)
  · exact lt_of_le_of_lt (lintegral_mono (g := fun _ => (k:ℝ≥0∞))
      (familyStop_bound a γ u b θ k)) (by simp)

/-- Signed finite-band jump sums converge in mean to the actual jump sum
and to its compensator in expectation. No integrability of the uncapped
clock in expectation is needed. -/
theorem vector_compensation_limit (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ k : ℕ, ∀ (φ : (ι → ℝ) → ℝ) (B : ℝ),
      BoundedDerivatives φ B →
      let τ := familyStop a γ u b θ k
      let J := markBill D.N τ (atomError X b φ)
      let K := markBill (fun _ => intensity a) τ (markError X γ u b φ)
      let Jn := fun n => markBill D.N τ (bandError D μ X θ γ u b φ (j n))
      Tendsto (fun n => ∫ ω, |Jn n ω - J ω| ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, Jn n ω ∂P) atTop (𝓝 (∫ ω, K ω ∂P)) := by
  obtain ⟨j,hj,hp,hm⟩ := vector_remove_mean S hb hθ ht
  refine ⟨j,hj,?_⟩
  intro k φ B h τ J K Jn
  obtain ⟨hi,_,he⟩ := vector_compensation S hb hθ ht h k
  obtain ⟨hg,hl,_⟩ := hm k φ B h
  have hn (n) : Integrable (Jn n) P := (bandError_compensation S hb hθ ht h k (j n)).1
  have hL : Tendsto (fun n => ∫ ω, |Jn n ω - J ω| ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) hl
    refine integral_mono_ae ((hn n).sub hi).abs (hg n).1 ?_
    filter_upwards [hp,atomError_ae S hb] with ω hw hx
    obtain ⟨h₁,h₂,_⟩ := (hw (τ ω) (min_le_left ..) φ B h).1
    change |(∫ p in before (τ ω), bandError D μ X θ γ u b φ (j n) ω p ∂D.N ω) -
      (∫ p in before (τ ω), atomError X b φ ω p ∂D.N ω)| ≤ _
    rw [← integral_sub (h₂ n) h₁]
    refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
    filter_upwards [ae_restrict_of_ae (hx φ)] with p he'
    simp only [movingGap,he']
  refine ⟨hL,?_⟩
  rw [← he,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hL
  rw [Real.dist_eq,← integral_sub (hn n) hi]
  exact abs_integral_le_integral_abs

end Unified.Theory09
