import Unified.Theory09.BandPredictable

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

def movingGap (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ)
    (φ : (ι → ℝ) → ℝ) (n : ℕ) (ω : Ω) (p : Point) :=
  |bandError D μ X θ γ u b φ n ω p - markError X γ u b φ ω p|

theorem movingGap_bound (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (h : BoundedDerivatives φ B) (θ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) (p : Point) (hp : p.1 ≤ θ ω) :
    ‖movingGap D μ X θ γ u b φ n ω p‖ₑ ≤
      ENNReal.ofReal (2*B + 2*B) * Stable.cost (jumpSize γ u b (ω,p)) := by
  have hB := (norm_nonneg _).trans (h.first 0)
  let d := jumpSize γ u b (ω,p)
  have h₁ : ‖bandError D μ X θ γ u b φ n ω p‖ ≤ 2*B * (Stable.cost d).toReal :=
    vectorError_dom h _ _ (band_jump_control S hb θ ω p hp n)
  have h₂ : ‖markError X γ u b φ ω p‖ ≤ 2*B * (Stable.cost d).toReal :=
    vectorError_dom h _ _ le_rfl
  rw [← ofReal_norm,movingGap,Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal ((norm_sub_le ..).trans (add_le_add h₁ h₂))).trans ?_
  rw [← add_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal (cost_finite _)]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem movingGap_paid (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (h : BoundedDerivatives φ B) (k n : ℕ) :
    let τ := familyStop a γ u b θ k
    let A := movingGap D μ X θ γ u b φ n
    compensatedBill D τ A ∧ ∀ ω,
      ‖markBill (fun _ => intensity a) τ A ω‖ ≤
        (ENNReal.ofReal (2*B + 2*B) * k).toReal := by
  intro τ A
  let C := ENNReal.ofReal (2*B + 2*B)
  have hC : C < ∞ := ENNReal.ofReal_lt_top
  have hm (ω : Ω) (p : Point) (hp : p.1 ≤ τ ω) :
      ‖A ω p‖ₑ ≤ C * Stable.cost (jumpSize γ u b (ω,p)) :=
    movingGap_bound S hb h θ n ω p (hp.trans (min_le_left ..))
  have hi (ω) : spent a (jumpSize γ u b) ω (τ ω) ≤ k := familyStop_bound a γ u b θ k ω
  constructor
  · obtain ⟨v,hv,he⟩ := markError_pred S hb h
    obtain ⟨w,hw,he'⟩ := bandError_pred S hb hθ h n
    have hvw : MarkedPredictable F (fun z => |w z - v z|) :=
      continuous_abs.measurable.comp (Measurable.sub hw hv)
    refine bill_of_majorant D (familyStop_stopping S hb hθ k)
      (fun ω => (min_le_left ..).trans (ht ω)) hvw ?_ hC hm
      (lt_of_le_of_lt (lintegral_mono (g := fun _ => (k:ℝ≥0∞)) hi) (by simp))
    filter_upwards [he,he'] with ω hv' hw' p hp
    rw [show A ω p = |bandError D μ X θ γ u b φ n ω p -
      markError X γ u b φ ω p| from rfl,hv' p hp,hw' p hp]
  · intro ω
    have hl : ‖markBill (fun _ => intensity a) τ A ω‖ₑ ≤ C * k := by
      apply (eNorm_integral_le_lintegral_eNorm _).trans
      refine le_trans ?_ (mul_le_mul_right (hi ω) C)
      rw [spent,← lintegral_const_mul' _ _ hC.ne]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (before_meas _)] with p hp
      exact hm ω p hp
    simpa only [toReal_eNorm] using ENNReal.toReal_mono
      (ENNReal.mul_lt_top hC (ENNReal.natCast_lt_top k)).ne hl

/-- One subsequence for every cost layer and every test. The two absolute
errors have equal means at each index, and these finite means vanish. -/
theorem vector_remove_mean (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
    (∀ᵐ ω ∂P, ∀ t ≤ θ ω, ∀ (φ : (ι → ℝ) → ℝ) (B : ℝ), BoundedDerivatives φ B →
      let Y := fun n => bandError D μ X θ γ u b φ (j n) ω
      errorConvergence (D.N ω) t Y (atomError X b φ ω) ∧
      errorConvergence (intensity a) t Y (markError X γ u b φ ω)) ∧
    ∀ k : ℕ, ∀ (φ : (ι → ℝ) → ℝ) (B : ℝ),
      BoundedDerivatives φ B →
      let τ := familyStop a γ u b θ k
      let A := fun n => movingGap D μ X θ γ u b φ (j n)
      (∀ n, compensatedBill D τ (A n)) ∧
      Tendsto (fun n => ∫ ω, markBill D.N τ (A n) ω ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, markBill (fun _ => intensity a) τ (A n) ω ∂P) atTop (𝓝 0) := by
  obtain ⟨j,hj,hv⟩ := vector_remove_actual S hθ ht hb
  refine ⟨j,hj,hv,?_⟩
  intro k φ B h τ A
  have hp (n) := movingGap_paid S hb hθ ht h k (j n)
  suffices H : Tendsto (fun n => ∫ ω, markBill (fun _ => intensity a) τ (A n) ω ∂P)
      atTop (𝓝 0) from
    ⟨fun n => (hp n).1,H.congr' (.of_forall fun n => (hp n).1.2.2.symm),H⟩
  have h0 : (0:ℝ) = ∫ _ : Ω, (0:ℝ) ∂P := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (ENNReal.ofReal (2*B + 2*B) * k).toReal)
    (fun n => (hp n).1.2.1.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hp n).2) ?_
  filter_upwards [hv] with ω hw
  exact (hw (τ ω) (min_le_left ..) φ B h).2.2.2

end Unified.Theory09
