import Unified.Theory09.MarkComp

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}


def expPaid (X : Paths.Process Ω) (u : Paths.Field Ω) (γ : ℝ) (f : ℝ → ℝ)
    (ω : Ω) (p : Point) := expError (beforeMark X f ω p) (markField γ u f ω p)

theorem exp_compensation (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f)
    (hn : ∀ x, 0 ≤ f x) (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (ht : ∀ ω, θ ω ≤ T)
    (hb : (∫⁻ ω, spent a (fun z => markField γ u f z.1 z.2) ω (θ ω) ∂P) < ∞) :
    compensatedBill D θ (expPaid X u γ f) := by
  obtain ⟨H,hm,h₀,he⟩ := predict_past S hf
  let v := fun z : Ω × Point => markField γ u f z.1 z.2
  let U := fun z : Ω × Point => min (H (z.2.1,z.1)) 1 * psi (v z)
  have hv : MarkedPredictable F v :=
    markField_predictable S.paths.predictable γ hf.1.continuous.measurable
  have hU : MarkedPredictable F U := by
    have hp : Measurable psi := by unfold psi; fun_prop
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.mul (Measurable.min (hm.comp measurable_fst) measurable_const) (hp.comp hv)
  refine bill_compensation D hU hθ ht ?_ (lt_of_le_of_lt ?_ hb)
  · filter_upwards [he] with ω hw p hp
    have hx : 0 ≤ beforeMark X f ω p := integral_nonneg hn
    change Real.exp (-beforeMark X f ω p) * psi (v (ω,p)) =
      min (H (p.1,ω)) 1 * psi (v (ω,p))
    unfold beforeMark at hx ⊢
    rw [hw _ hp,min_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))]
  · apply lintegral_mono
    intro ω
    apply lintegral_mono
    intro p
    dsimp only [U]
    rw [eNorm_mul]
    refine (mul_le_of_le_one_left' ?_).trans (psi_cost (mark_pos γ u hn (ω,p)))
    rw [← ofReal_norm,Real.norm_of_nonneg (le_min (h₀ _) zero_le_one)]
    exact ENNReal.ofReal_le_one.mpr (min_le_right ..)

def expAtom (X : Paths.Process Ω) (u : Paths.Field Ω) (γ : ℝ) (f : ℝ → ℝ)
    (ω : Ω) (p : Point) :=
  Real.exp (-atMark X f ω p) - Real.exp (-beforeMark X f ω p) +
    Real.exp (-beforeMark X f ω p) * markField γ u f ω p

variable [F.IsComplete P] [F.IsRightContinuous]

theorem exp_stopped_mean (S : LocalSolution D γ μ X u) (T : ℝ≥0) (L R n : ℕ) :
    let v := fun z : Ω × Point => markField γ u (test R) z.1 z.2
    let τ := doubleStop a v X T L n
    let J := markBill D.N τ (expAtom X u γ (test R))
    let B := fun ω => noiseDrift (stableRate a) γ (fun s => X s ω) u ω R (τ ω)
    (∀ᵐ ω ∂P, B ω < ∞) ∧ Integrable J P ∧ Integrable (fun ω => (B ω).toReal) P ∧
    (∫ ω, J ω ∂P) = ∫ ω, (B ω).toReal ∂P := by
  intro v τ J B
  have hf : Gaussian.IsTest (test R) := test_smooth R
  obtain ⟨_,_,hτ,_,_⟩ := stopped_exponential S hf (test_nonneg R) T L n
  have ht (ω : Ω) : τ ω ≤ T := (min_le_left ..).trans (massStop_le _ _ _)
  have hb : (∫⁻ ω, spent a v ω (τ ω) ∂P) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (n:ℝ≥0∞)) ?_) (by simp)
    exact fun ω => (spent_mono a v ω (min_le_right ..)).trans (costStop_bound a v n ω)
  obtain ⟨hJ,hB,he⟩ := exp_compensation S hf (test_nonneg R) hτ ht hb
  have hj : J =ᵐ[P] markBill D.N τ (expPaid X u γ (test R)) := by
    filter_upwards [projection_exp_jump S hf,D.unit_atoms] with ω hw hu
    apply setIntegral_congr_ae (before_meas _)
    filter_upwards [hu] with p hp _
    exact hw p (one_pos.trans_le hp).ne'
  have hν : (fun ω => (B ω).toReal) =ᵐ[P]
      markBill (fun _ => intensity a) τ (expPaid X u γ (test R)) := by
    filter_upwards [exp_noise S R] with ω hw
    unfold B
    rw [hw,ENNReal.toReal_ofReal]
    · rfl
    · exact integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (psi_nonneg _)
  refine ⟨?_,hJ.congr hj.symm,hB.congr hν.symm,?_⟩
  · filter_upwards [exp_noise S R] with ω hw
    unfold B
    rw [hw]
    exact ENNReal.ofReal_lt_top
  · exact (integral_congr_ae hj).trans (he.trans (integral_congr_ae hν.symm))

end Unified.Theory09
