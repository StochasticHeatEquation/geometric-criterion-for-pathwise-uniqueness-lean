import L43.RelativeRead

/-! Recover the field after the cut using the actual state at that cut.
No time regularity of the state or extra expectation bound is required. -/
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


theorem initial_pair (T l : ℝ≥0) (μ : FiniteMeasure ℝ) (x : Space) :
    ⟪x-past l x,Conv.init T μ⟫ = massRead (heatTest l (restartTest T l x)) 0 μ := by
  unfold Conv.init massRead
  rw [← integral_inner (Conv.atom_integrable T 0 μ)]
  exact integral_congr_ae (ae_of_all _ fun y => restart_test_value T l 0 bot_le x y)

variable {X Z : ℝ≥0 → Ω → Space}

include hu hb hc in
theorem projection (hl : l ≤ T) (hp : PredictableField F v) (hf : Square P T univ v)
    (hx : Jump Conv.basis D (drive freeHeat T c v) 0 T (bandSet U (Ioi 0)) X)
    (hz : Jump Conv.basis D (drive freeHeat T c (afterCut l v)) 0 T (bandSet U (Ioi 0)) Z)
    (hy : FullFormulas D l U c v (Y l) (heatTest l) (starts l ξ)) :
    ∀ᵐ ω ∂P, (Conv.init T (ξ ω) + X T ω) - past l (Conv.init T (ξ ω) + X T ω) =
      measureOutput T l (Y l ω) + Z T ω := by
  have h (x : Space) : ∀ᵐ ω ∂P, ⟪x - past l x,Conv.init T (ξ ω) + X T ω⟫ =
      ⟪x,measureOutput T l (Y l ω) + Z T ω⟫ := by
    obtain ⟨hm,B,hB⟩ := restart_test_bound T l x
    obtain ⟨J,hJ,e⟩ := hy _ hm B hB
    filter_upwards [e,split_restart_noise D hu hb hl hc hp hf hx hz x hJ] with ω he hn
    rw [inner_add_right,inner_add_right,initial_pair T l,measure_output_read]
    change (∫ y, ⟪x,Conv.atom T l y⟫ ∂(Y l ω).toMeasure) =
      massRead (heatTest l (restartTest T l x)) 0 (ξ ω) + J l ω at he
    rw [he,← hn]
    ring
  filter_upwards [ae_all_iff.mpr (fun i => h (Conv.basis i))] with ω hw
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_sub_right,
    ← past_inner,← inner_sub_left]
  exact hw i

include hu hb hc in
theorem past_state (hl : l ≤ T) (hp : PredictableField F v) (hf : Square P T univ v)
    (hx : Jump Conv.basis D (drive freeHeat T c v) 0 T (bandSet U (Ioi 0)) X)
    (hz : Jump Conv.basis D (drive freeHeat T c (afterCut l v)) 0 T (bandSet U (Ioi 0)) Z)
    (hy : FullFormulas D l U c v (Y l) (heatTest l) (starts l ξ))
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, slice v ω p = startFlow ξ ω p + X T ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, (l:ℝ) < p.1 →
      slice v ω p = HeatStart.evolve (Y l ω) (p.1-l) p.2 + Z T ω p := by
  filter_upwards [he,projection D hu hb hc hl hp hf hx hz hy] with ω hw h
  let A := Conv.init T (ξ ω) + X T ω
  let B := measureOutput T l (Y l ω)
  have ha := Conv.init_ae T (ξ ω)
  have hb' := measure_output_ae T l (Y l ω)
  rw [spaceTime_eq] at ha hb' hw ⊢
  filter_upwards [ha,hb',hw,ae_restrict_of_ae (Lp.coeFn_add (Conv.init T (ξ ω)) (X T ω)),
    ae_restrict_of_ae (Lp.coeFn_sub A (past l A)),ae_restrict_of_ae (past_ae l A),
    ae_restrict_of_ae (Lp.coeFn_add B (Z T ω))] with p ha hb' hw h1 h2 h3 h4 ht
  have ht' : l < p.1.toNNReal := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (l.coe_nonneg.trans ht.le)]
    exact ht
  have h5 := congrArg (fun x : Space => x p) h
  change (A-past l A : Space) p = (B+Z T ω : Space) p at h5
  rw [h2,h4,Pi.sub_apply,h3,indicator_of_notMem (show p ∉ Prod.fst ⁻¹' Iic (l:ℝ) from ht.not_ge),
    sub_zero,Pi.add_apply] at h5
  unfold A B at h5
  rw [h1,Pi.add_apply,ha,hb',ite_eq_left ht'] at h5
  exact hw.trans h5

end Unified.Theory11.Restart43

#print axioms Unified.Theory11.Restart43.past_state
