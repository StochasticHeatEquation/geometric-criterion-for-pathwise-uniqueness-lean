import Unified.DotTakeover.B31.HistoryDense

/-! The replay event quantifies over one countable set of smooth tests
and rational endpoints. It contains no stochastic integrals on the new
space, nor any assertions about existence of a solution. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight SHEClosed.Weighted

def test (q : ℚ) (f : ℝ →ᵇ ℝ) := onTime (Real.toNNReal q) (ramp (Real.toNNReal q) f)
def topTime (q : ℚ) := ⌈(q:ℝ)⌉₊
theorem topTime_ge (q : ℚ) : (q:ℝ) ≤ ((topTime q : ℝ≥0) : ℝ) := by
  simpa [topTime] using Nat.le_ceil (q:ℝ)
def reading (j : Jet) (q : ℚ) (μ : FiniteMeasure ℝ) (z : State) :=
  primitive j q z.1 - startTerm j q μ

theorem reading_meas (j : Jet) {q : ℚ} (hq : 0 < (q:ℝ)) :
    Measurable (fun p : FiniteMeasure ℝ × State => reading j q p.1 p.2) := by
  letI : BorelSpace (FiniteMeasure ℝ) := Unified.Theory15.stateBorel
  letI : SecondCountableTopology (FiniteMeasure ℝ) := Unified.Theory15.stateSecondCountable
  have hc : Continuous (fun μ : FiniteMeasure ℝ => ∫ x, phi j x ∂μ) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id (phi j)
  exact ((continuous_primitive j hq).measurable.comp (measurable_fst.comp measurable_snd)).sub
    (measurable_const.mul (hc.measurable.comp measurable_fst))

def Replay (a γ : ℝ) (μ : FiniteMeasure ℝ) (ν : Measure State) :=
  ∃ d : ℕ × ℕ → Jet, Dense d ∧ ∀ i, ∀ q : ℚ, 0 < (q:ℝ) → ∃ s,
    ∀ᵐ z ∂ν, (z,reading (d i) q μ z) ∈
      GoodGraph a γ (test q (phi (d i))) (topTime q) s

variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → State} {H : ℝ≥0 → Test → Ω → ℝ}
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {L : Ω → B} {ξ : B → FiniteMeasure ℝ}

private theorem measurable_reading_pair {D E Λ : Type*}
    [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace Λ]
    (f : D → E → ℝ) (x : Λ → D) (z : Λ → E)
    (hf : Measurable (fun p : D × E => f p.1 p.2))
    (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun w => f (x w) (z w)) :=
  hf.comp (hx.prodMk hz)

set_option maxHeartbeats 2400000 in
private theorem reading_eq_noise (ht : Trace P a γ Z H) (ho : Original P (ξ ∘ L) Z H)
    (j : Jet) (q : ℚ) (hq : 0 < (q:ℝ)) :
    ∀ᵐ ω ∂P, reading j q (ξ (L ω)) (Z ω) = H (topTime q) (test q (phi j)) ω := by
  filter_upwards [ho j q hq,ramp_agrees ht.tests (phi j) hq (topTime_ge q)]
    with ω h₁ h₂ using h₁.trans h₂.symm

set_option maxHeartbeats 2400000 in
theorem conditional_reading [Nonempty State] (ha : Admissible a γ)
    (hL : Measurable L) (hξ : Measurable ξ) (hz : Measurable Z)
    (ht : Trace P a γ Z H) (ho : Original P (ξ ∘ L) Z H)
    (j : Jet) (q : ℚ) (hq : 0 < (q:ℝ)) :
    ∀ᵐ b ∂P.map L, ∃ s, ∀ᵐ z ∂condDistrib Z L P b,
      (z,reading j q (ξ b) z) ∈ GoodGraph a γ (test q (phi j)) (topTime q) s := by
  let U : B × State → ℝ := fun p => reading j q (ξ p.1) p.2
  have hm : Measurable U :=
    measurable_reading_pair (reading j q) (fun p : B × State => ξ p.1) Prod.snd
      (reading_meas j hq) (hξ.comp measurable_fst) measurable_snd
  have hg : Good (test q (phi j)) := ramp_good _ _
  have he : ∀ᵐ ω ∂P, U (L ω,Z ω) = H (topTime q) (test q (phi j)) ω :=
    reading_eq_noise (P:=P) (L:=L) (ξ:=ξ) (Z:=Z) (H:=H) ht ho j q hq
  exact transfer (P:=P) (Z:=Z) (L:=L) (u:=U) (N:=topTime q)
    (g:=test q (phi j)) (Y:=H (topTime q) (test q (phi j))) ha hg hL hz
    (ht.risk (topTime q) (test q (phi j)) hg) hm he

set_option maxHeartbeats 2400000 in
theorem conditional_replay [Nonempty State] (ha : Admissible a γ)
    (hL : Measurable L) (hξ : Measurable ξ) (hz : Measurable Z)
    (ht : Trace P a γ Z H) (ho : Original P (ξ ∘ L) Z H) :
    ∀ᵐ b ∂P.map L, Replay a γ (ξ b) (condDistrib Z L P b) := by
  obtain ⟨d,hd⟩ := jet_family
  have step (i : ℕ × ℕ) (q : ℚ) : ∀ᵐ b ∂P.map L, 0 < (q:ℝ) → ∃ s,
      ∀ᵐ z ∂condDistrib Z L P b, (z,reading (d i) q (ξ b) z) ∈
        GoodGraph a γ (test q (phi (d i))) (topTime q) s := by
    by_cases hq : 0 < (q:ℝ)
    · exact (conditional_reading ha hL hξ hz ht ho (d i) q hq).mono fun _ h _ => h
    exact ae_of_all _ fun _ h => (hq h).elim
  exact (ae_all_iff.mpr fun i => ae_all_iff.mpr (step i)).mono fun _ h => ⟨d,hd,h⟩

theorem test_limit (hs : Tests P H) {f : ℕ → ℝ →ᵇ ℝ} {g : ℝ →ᵇ ℝ}
    (hf : Approaches f g) (q : ℚ) :
    TendstoInMeasure P (fun n => rampAt H (f n) q) atTop (rampAt H g q) := by
  let T := Real.toNNReal q
  obtain ⟨B,hB⟩ := hf.bound
  have hb0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  refine (hs.blocks g T).limit (g:=fun n => test q (f n)) (h:=test q g)
    (B:=(T:ℝ) * B) (fun n => (ramp_good T (f n)).1) ?_ (ramp_good T g) ?_
  · intro n z
    change ‖onTime T (ramp T (f n)) z‖ ≤ _
    by_cases hz : z.1 ∈ Ioc 0 T
    · rw [onTime,indicator_of_mem hz,ramp,norm_mul,
        Real.norm_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.2))]
      exact mul_le_mul (sub_le_self _ z.1.val_nonneg) (hB n _) (norm_nonneg _) T.val_nonneg
    rw [onTime,indicator_of_notMem hz,norm_zero]
    exact mul_nonneg T.val_nonneg hb0
  · intro z
    change Tendsto (fun n => onTime T (ramp T (f n)) z) atTop (𝓝 (onTime T (ramp T g) z))
    by_cases hz : z.1 ∈ Ioc 0 T
    · simp only [onTime,indicator_of_mem hz,ramp]
      exact (hf.point z.2).const_mul _
    simp only [onTime,indicator_of_notMem hz]
    exact tendsto_const_nhds

set_option maxHeartbeats 1600000 in
private theorem replay_grid (ha : Admissible a γ) (hz : Measurable Z)
    (ht : Trace P a γ Z H) (j : Jet) (q : ℚ) (hq : 0 < (q:ℝ))
    (hs : ∃ s, ∀ᵐ z ∂P.map Z,
      (z,reading j q μ z) ∈ GoodGraph a γ (test q (phi j)) (topTime q) s) :
    ∀ᵐ ω ∂P, reading j q μ (Z ω) = rampAt H (phi j) q ω := by
  obtain ⟨s,hg⟩ := hs
  have hm : Measurable (fun ω => reading j q μ (Z ω)) :=
    measurable_reading_pair (reading j q) (fun _ : Ω => μ) Z
      (reading_meas j hq) measurable_const hz
  have htest : Good (test q (phi j)) := ramp_good _ _
  have hg' := ae_of_ae_map hz.aemeasurable hg
  have he := identify_graph (P:=P) (Z:=Z) (g:=test q (phi j)) (N:=topTime q)
    (Y:=H (topTime q) (test q (phi j))) (s:=s) (U:=fun ω => reading j q μ (Z ω))
    ha htest hz (ht.risk (topTime q) (test q (phi j)) htest) hm hg'
  exact he.trans (ramp_agrees ht.tests (phi j) hq (topTime_ge q))

set_option maxHeartbeats 1600000 in
theorem replay {ν : Measure State} (ha : Admissible a γ)
    (hr : Replay a γ μ ν) (hz : Measurable Z) (he : P.map Z = ν)
    (ht : Trace P a γ Z H) : Ramps P μ (Prod.fst ∘ Z) H := by
  obtain ⟨d,hd,hs⟩ := hr
  intro j q hq
  have on_grid (i) : ∀ᵐ ω ∂P,
      reading (d i) q μ (Z ω) = rampAt H (phi (d i)) q ω := by
    have hs' := hs i q hq
    rw [← he] at hs'
    exact replay_grid (P:=P) (μ:=μ) (Z:=Z) (H:=H) ha hz ht (d i) q hq hs'
  obtain ⟨i,hf,hg⟩ := hd j
  obtain ⟨σ,hσ,hl⟩ := (test_limit ht.tests hf q).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr on_grid,hl] with ω hω hlim
  exact tendsto_nhds_unique_of_eventuallyEq
    ((residual_limit (u:=fun n => d (i n)) hf hg μ hq (Z ω).1).comp hσ.tendsto_atTop)
    hlim (Eventually.of_forall fun n => hω (i (σ n)))

end SHEUnified.Group11.Fibre
