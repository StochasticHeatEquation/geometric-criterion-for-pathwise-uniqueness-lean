import Unified.Theory09.VectorActual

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

def familyStop (a : Index) (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ)
    (θ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) :=
  min (θ ω) (costStop a (jumpSize γ u b) n ω)

theorem familyStop_stopping [F.IsRightContinuous] (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (n : ℕ) :
    IsStoppingTime F (fun ω => (familyStop a γ u b θ n ω : WithTop ℝ≥0)) := by
  simp only [familyStop,WithTop.coe_min]
  exact hθ.min (costStop_stop (jumpSize_pred S hb) a n)

theorem familyStop_bound (a : Index) (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ)
    (θ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    spent a (jumpSize γ u b) ω (familyStop a γ u b θ n ω) ≤ n :=
  (spent_mono a _ ω (min_le_right ..)).trans (costStop_bound _ _ _ _)

theorem familyStop_exhausts (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (ht : ∀ ω, θ ω ≤ T) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, familyStop a γ u b θ n ω = θ ω := by
  filter_upwards [jumpSize_local S hb T] with ω hw
  obtain ⟨k,hk⟩ := exists_nat_gt T
  obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hw.ne
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hn'
  exact min_eq_left ((ht ω).trans (costStop_ge
    (hk.le.trans (Nat.cast_le.mpr hn)) (hj.le.trans (Nat.cast_le.mpr hn'))))

theorem vectorError_eBound (h : BoundedDerivatives φ B) (y z : ι → ℝ) {d : ℝ}
    (hd : ‖z‖ ≤ d) :
    ‖vectorError φ y z‖ₑ ≤ ENNReal.ofReal (2*B) * Stable.cost d := by
  have hB := (norm_nonneg _).trans (h.first y)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (vectorError_dom h y z hd)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal (cost_finite _)]

omit [IsProbabilityMeasure P] in
theorem vector_paid {v : Ω × Point → ℝ} {C : ℝ≥0∞} (hC : C < ∞)
    (h : ∀ ω (p : Point), p.1 ≤ θ ω → ‖v (ω,p)‖ₑ ≤ C * Stable.cost (jumpSize γ u b (ω,p)))
    (hi : (∫⁻ ω, spent a (jumpSize γ u b) ω (θ ω) ∂P) < ∞) :
    (∫⁻ ω, ∫⁻ p in before (θ ω), ‖v (ω,p)‖ₑ ∂intensity a ∂P) < ∞ := by
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC hi)
  rw [← lintegral_const_mul' _ _ hC.ne]
  apply lintegral_mono
  intro ω
  change _ ≤ C * spent a (jumpSize γ u b) ω (θ ω)
  rw [spent,← lintegral_const_mul' _ _ hC.ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (before_meas _)] with p hp
  exact h ω p hp

theorem markError_pred (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (h : BoundedDerivatives φ B) :
    ∃ v : Ω × Point → ℝ, MarkedPredictable F v ∧
      ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 → markError X γ u b φ ω p = v (ω,p) := by
  choose H hm _ he using fun i => predict_past S (hb i)
  let L := fun z : Ω × Point => fun i => -Real.log (H i (z.2.1,z.1))
  refine ⟨fun z => vectorError φ (L z) (markVector γ u b z),?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hy : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => L (p.1.2,p.1.1,p.2)) :=
      Measurable.of_eval fun i => (hm i).log.neg.comp measurable_fst
    have hz : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => markVector γ u b (p.1.2,p.1.1,p.2)) :=
      Measurable.of_eval fun i => markField_predictable S.paths.predictable γ
        (hb i).1.continuous.measurable
    exact vectorError_meas (vectorError_cont h) hy hz
  · filter_upwards [ae_all_iff.mpr he] with ω hw p hp
    have eq : L (ω,p) = pastVector X b ω p := by
      funext i
      simp only [L,pastVector,beforeMark,hw i _ hp,Real.log_exp,neg_neg]
    simp only [markError,eq]

theorem bill_of_majorant (D : MarkedPRM a P F)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    {v : Ω × Point → ℝ} {A : Ω → Point → ℝ} (hv : MarkedPredictable F v)
    (he : ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 → A ω p = v (ω,p))
    {C : ℝ≥0∞} (hC : C < ∞)
    (h : ∀ ω (p : Point), p.1 ≤ θ ω → ‖A ω p‖ₑ ≤ C * Stable.cost (jumpSize γ u b (ω,p)))
    (hi : (∫⁻ ω, spent a (jumpSize γ u b) ω (θ ω) ∂P) < ∞) :
    compensatedBill D θ A := by
  refine bill_compensation D hv hθ ht he ?_
  have hc := vector_paid (v := fun z => A z.1 z.2) hC h hi
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hc
  filter_upwards [he] with ω hw
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
    (time_fibre_null a 0))] with p hp
  rw [hw p (lt_of_le_of_ne bot_le (Ne.symm hp))]

theorem markError_compensated (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (h : BoundedDerivatives φ B)
    (hi : (∫⁻ ω, spent a (jumpSize γ u b) ω (θ ω) ∂P) < ∞) :
    compensatedBill D θ (markError X γ u b φ) := by
  obtain ⟨v,hv,he⟩ := markError_pred S hb h
  exact bill_of_majorant D hθ ht hv he (C := ENNReal.ofReal (2*B))
    ENNReal.ofReal_lt_top (fun ω p _ => vectorError_eBound h _ _ le_rfl) hi

theorem vector_compensation [F.IsComplete P] [F.IsRightContinuous]
    (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (h : BoundedDerivatives φ B) (n : ℕ) :
    let τ := familyStop a γ u b θ n
    let J := markBill D.N τ (atomError X b φ)
    let K := markBill (fun _ => intensity a) τ (markError X γ u b φ)
    Integrable J P ∧ Integrable K P ∧ (∫ ω, J ω ∂P) = ∫ ω, K ω ∂P := by
  intro τ J K
  have hi : (∫⁻ ω, spent a (jumpSize γ u b) ω (τ ω) ∂P) < ∞ :=
    lt_of_le_of_lt (lintegral_mono (g := fun _ => (n:ℝ≥0∞))
      (familyStop_bound a γ u b θ n)) (by simp)
  obtain ⟨hJ,hK,hm⟩ := markError_compensated S hb (familyStop_stopping S hb hθ n)
    (fun ω => (min_le_left ..).trans (ht ω)) h hi
  have he : J =ᵐ[P] markBill D.N τ (markError X γ u b φ) := by
    filter_upwards [atomError_ae S hb] with ω hw
    exact integral_congr_ae (ae_restrict_of_ae (hw φ))
  exact ⟨hJ.congr he.symm,hK,(integral_congr_ae he).trans hm⟩

end Unified.Theory09
