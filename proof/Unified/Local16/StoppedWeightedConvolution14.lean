import Unified.Local16.SharpWeightedPulled14
import Unified.Local16.SharpWeightedPrefix14
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace SHEG14.SharpWeighted
open Unified Unified.Theory15.AfterCut Unified.Local16.Window05 Unified.Local16.ClockRoot
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : ℝ}

/-- The original physical driver's unchanged stochastic compensation, applied to
the exact pulled back Hilbert integrand, not an auxiliary driver. -/
def PulledHilbert (d : Driver P F a) (r s δ : ℝ≥0)
    (G : ℝ≥0 → Ω → ℝ → E 0 δ) (N : ℝ≥0 → Ω → E 0 δ) : Prop :=
  match d with
  | .white W => ∃ (p : Tail.Pred F (restoreH r s δ 2 G))
      (hf : ∀ᵐ ω ∂P, Tail.clock 2 r (time r s δ) (restoreH r s δ 2 G) ω ≠ ∞),
      Tail.Walsh W (basis 0 δ) p hf N
  | .marked (δ := α) L =>
      Tail.Jump (basis 0 δ) L (restoreH r s δ α.val G) r (time r s δ) univ N

variable {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {r s δ : ℝ≥0} {D γ : ℝ} {c : Scheme a} {d : Driver P F a}
    {τ : Ω → ℝ≥0}

theorem pulled_actual (h : Local16.SchemePath d c γ μ X u)
    (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D)
    (hτ : IsStoppingTime (segment F r s) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτ' : ∀ ω, τ ω ≤ δ) :
    ∃ N, PulledHilbert d r s δ (segmentG r hs hD c γ X u τ) N ∧
      ∀ᵐ ω ∂P, ⇑(initialTerm r hs hD a γ X ω + N (time r s δ) ω) =ᵐ[slab 0 (τ ω)]
        weightedField X u r s a γ D ω := by
  obtain ⟨ha,hg,hx⟩ := original_inputs h
  have hd : 0 < D := by linarith [show (0:ℝ) ≤ δ from δ.coe_nonneg]
  have hm := (initial_meas hx.adapted r hs a γ hd).inv
  have hb (ω : Ω) : |(initial X r s a γ D ω)⁻¹| ≤ 1 := by
    have hp := zero_lt_one.trans_le (initial_ge X r s a γ D ω)
    rw [abs_of_pos (inv_pos.mpr hp)]
    exact inv_le_one_of_one_le₀ (initial_ge X r s a γ D ω)
  have hσ := translate_stop hs hτ
  have hσr : ∀ᵐ ω ∂P, r ≤ time r s (τ ω) := Filter.Eventually.of_forall fun _ => le_self_add
  have hT : r ≤ time r s δ := le_self_add
  have hEq := restoreH_eq ha hg r hs hD c X u τ
  have hq := Unified.Theory15.cut_equation h
  obtain ⟨M,hM,hpre⟩ := Unified.Theory15.AfterCut.equation hq r (time r s δ)
  have hfinish (N : ℝ≥0 → Ω → E 0 δ)
      (hN : ∀ᵐ ω ∂P, N (time r s δ) ω = (initial X r s a γ D ω)⁻¹ •
        physicalOp r hs hD (k a γ) (M (min (time r s δ) (time r s (τ ω))) ω)) :
      ∀ᵐ ω ∂P, ⇑(initialTerm r hs hD a γ X ω + N (time r s δ) ω) =ᵐ[slab 0 (τ ω)]
        weightedField X u r s a γ D ω := by
    filter_upwards [hN,hpre] with ω hN hP
    rw [hN,min_eq_right ((time_strict r hs).monotone (hτ' ω))]
    exact physical_prefix r hs hD X u a γ M ω hP.2 (hτ' ω)
  cases d with
  | white W =>
    obtain ⟨p,hf,hj⟩ := hM
    obtain ⟨N,hN,he⟩ := mapped_walsh (e:=basis 0 δ) (physicalOp r hs hD (k 2 γ))
      p hf hj hm hb hT hσ hσr
    refine ⟨N,?_,hfinish N he⟩
    unfold PulledHilbert
    rw [hEq]
    exact hN
  | @marked α L =>
    change MarkedEquation L c γ μ X u at hq
    have p := Unified.Theory15.AfterCut.pred (amplitude_pred c γ hq.choose.predictable) r (time r s δ)
    have hf := Unified.Theory15.AfterCut.clock (zero_lt_one.trans α.property.1) r
      (Conv.RootPath.stable_clock hq (time r s δ))
    obtain ⟨N,hN,he⟩ := mapped_jump (e:=basis 0 δ) (physicalOp r hs hD (k α.val γ))
      hM p hf hm hb hσ
    refine ⟨N,?_,hfinish N he⟩
    change Tail.Jump (basis 0 δ) L (restoreH r s δ α.val (segmentG r hs hD c γ X u τ)) r (time r s δ) univ N
    rw [hEq]
    exact hN

/-- Complete original stopped weighted convolution on the physical segment.
The regularized case is obtained by using the actual lower regularized
SchemePath, so its offset, active set, and driver are unchanged. -/
theorem stopped_weighted_convolution (h : Local16.SchemePath d c γ μ X u)
    (hs : 0 < s) (_hδ : 0 < δ) (hδ' : δ ≤ 1) (_hT : time r s δ ≤ 2)
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34)
    (hτ : IsStoppingTime (segment F r s) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτ' : ∀ ω, τ ω ≤ δ) {Q : Measure Ω} (hQ : Q ≪ P) :
    Paths.PredictableField (segment F r s).predictable (field u r s a γ) ∧
    Paths.RepresentsLeft P (Y X r s a γ) (field u r s a γ) ∧
    Measurable[F r] (initial X r s a γ D) ∧
    (∀ ω, 1 ≤ initial X r s a γ D ω) ∧
    (∀ v : ℝ≥0, v ≤ δ → ∀ z : ℝ,
      (⇑(kernelC r hs hD (k a γ) v z) =ᵐ[slab 0 δ] exactKernel D v z) ∧
      ‖kernelC r hs hD (k a γ) v z‖^2 ≤ sharpC) ∧
    (∀ ω, (⇑(initialTerm r hs hD a γ X ω) =ᵐ[slab 0 δ] initialN (Y X r s a γ 0 ω) D) ∧
      ‖initialTerm r hs hD a γ X ω‖^2 ≤ sharpC) ∧
    ∃ N, PulledHilbert d r s δ (segmentG r hs hD c γ X u τ) N ∧
      (∀ᵐ ω ∂P, ⇑(initialTerm r hs hD a γ X ω + N (time r s δ) ω) =ᵐ[slab 0 (τ ω)]
        weightedField X u r s a γ D ω) ∧
      ∀ᵐ ω ∂Q, ⇑(initialTerm r hs hD a γ X ω + N (time r s δ) ω) =ᵐ[slab 0 (τ ω)]
        weightedField X u r s a γ D ω := by
  obtain ⟨ha,hg,hx⟩ := original_inputs h
  have hd : 0 < D := by linarith [show (0:ℝ) ≤ δ from δ.coe_nonneg]
  obtain ⟨N,hN,he⟩ := pulled_actual h hs hD hτ hτ'
  refine ⟨field_predictable hx.predictable r hs a γ,field_left hx r hs γ,
    initial_meas hx.adapted r hs a γ hd,initial_ge _ _ _ _ _ _,
    fun v hv z => ⟨kernelC_ae r hs hD (k a γ) hv z,kernelC_bound r hs hD hD' hδ' (k a γ) hv z⟩,
    fun ω => ⟨initialTerm_ae r hs hD a γ X ω,initialTerm_bound r hs hD hD' hδ' a γ X ω⟩,
    N,hN,he,hQ.ae_le he⟩

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.pulled_actual
#print axioms SHEG14.SharpWeighted.stopped_weighted_convolution
#check @SHEG14.SharpWeighted.stopped_weighted_convolution
