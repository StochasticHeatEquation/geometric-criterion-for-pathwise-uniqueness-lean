import L43.Whole

/-! Restart the compensated integral without changing the deterministic inputs.
The split hypotheses here are identities for deterministic heat outputs only. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


variable {G H K : (ℝ → ℝ) → Ω → ℝ}

theorem sourced_read
    (hx : FullFormulas D l U c v (Y l) (heatTest l) G)
    (hy : FullFormulas D (l+h) U c v (Y (l+h)) (heatTest (l+h)) H)
    (he : ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ y, ‖φ y‖ ≤ B) →
      H φ =ᵐ[P] G (fun y => heatTest (l+h) φ (l,y)) + K φ) :
    FullFormulas (Shift.prm D l) h U (rel l c) (rel l v) (Y (l+h)) (heatTest h)
      (fun φ ω => startRead (Y l) (heatTest h φ) ω + K φ ω) := by
  have hs' := free_state_subtract D (show l ≤ l+h from le_self_add) hx hy he
  intro φ hm B hB
  obtain ⟨J,hJ,e⟩ := hs' φ hm B hB
  have hz : ∀ᵐ ω ∂P, J l ω = 0 := by
    refine zero_before D hJ ?_
    intro z h
    simp only [markPart,indicator,scalarRead,backward,afterCut,ite_eq_right h.not_gt,
      mul_zero,zero_smul,ite_self]
  have ht := Shift.compensated_shift (τ := fun _ => l) (isStoppingTime_const F l)
    hJ (E := Shift.prm D l) (fun _ => rfl)
  rw [shift_read] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [hz,e] with ω h0 he
  simp only [h0,sub_zero] at he ⊢
  rw [he]
  have he' : massRead (heatTest (l+h) φ) l (Y l ω) =
      startRead (Y l) (heatTest h φ) ω := by
    unfold startRead massRead
    apply integral_congr_ae
    filter_upwards with y
    simpa only [add_zero] using heat_translate l 0 h y φ
  rw [he']

variable {X Z : ℝ≥0 → Ω → Space}

include hu hb hc in
theorem sourced_projection (hl : l ≤ T) (hp : PredictableField F v) (hf : Square P T univ v)
    (hx : Jump Conv.basis D (drive freeHeat T c v) 0 T (bandSet U (Ioi 0)) X)
    (hz : Jump Conv.basis D (drive freeHeat T c (afterCut l v)) 0 T (bandSet U (Ioi 0)) Z)
    (hy : FullFormulas D l U c v (Y l) (heatTest l) G)
    {O R : Ω → Space}
    (ho : ∀ x : Space, ∀ᵐ ω ∂P, ⟪x-past l x,O ω⟫ =
      G (restartTest T l x) ω + ⟪x,R ω⟫) :
    ∀ᵐ ω ∂P, O ω + X T ω - past l (O ω + X T ω) =
      measureOutput T l (Y l ω) + R ω + Z T ω := by
  have h (x : Space) : ∀ᵐ ω ∂P, ⟪x - past l x,O ω + X T ω⟫ =
      ⟪x,measureOutput T l (Y l ω) + R ω + Z T ω⟫ := by
    obtain ⟨hm,B,hB⟩ := restart_test_bound T l x
    obtain ⟨J,hJ,e⟩ := hy _ hm B hB
    filter_upwards [e,split_restart_noise D hu hb hl hc hp hf hx hz x hJ,ho x] with ω he hn ho'
    rw [inner_add_right,inner_add_right,inner_add_right,ho',measure_output_read]
    change (∫ y, ⟪x,Conv.atom T l y⟫ ∂(Y l ω).toMeasure) =
      G (restartTest T l x) ω + J l ω at he
    rw [he,← hn]
    ring
  filter_upwards [ae_all_iff.mpr (fun i => h (Conv.basis i))] with ω hw
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_sub_right,
    ← past_inner,← inner_sub_left]
  exact hw i

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.sourced_read
#print axioms Unified.Theory11.Restart43.sourced_projection
