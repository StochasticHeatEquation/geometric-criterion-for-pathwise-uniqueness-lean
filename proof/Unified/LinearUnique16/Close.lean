import Unified.LinearUnique16.Source
import Unified.LinearUnique16.Drift
import Mathlib.Topology.Order.Cadlag
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C M : ℝ} {A : Heat}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ}

lemma right_grid {x : ℝ≥0 → ℝ} (hx : IsRightContinuousOn x (Iic T)) (ht : t ≤ T) :
    Tendsto (fun n => x (roundUp T n t)) atTop (𝓝 (x t)) := by
  have h := continuousWithinAt_inter_Ioi_iff_Ici.mp (hx t ht)
  exact h.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨roundUp_tendsto ht,Eventually.of_forall fun n => ⟨tick_le T n _,le_roundUp ht n⟩⟩)

lemma strictly_before {x y : ℝ≥0 → ℝ} (hx : IsRightContinuousOn x (Iic T))
    (hy : IsRightContinuousOn y (Iic T)) {a : ℝ≥0} (ha : a ≤ T)
    (he : ∀ n i, tick T n i ≤ a → x (tick T n i) = y (tick T n i))
    (ht : t < a) : x t = y t := by
  have h := ht.le.trans ha
  refine tendsto_nhds_unique ((right_grid hx h).congr' ?_) (right_grid hy h)
  filter_upwards [(roundUp_tendsto h).eventually (gt_mem_nhds ht)] with n hn
  exact he n (bin n t) hn.le

lemma endpoint_zero {x y : ℝ} {z : ℕ → ℝ} (h : Tendsto z atTop (𝓝 (x-y)))
    (hz : liminf (fun n => ‖z n‖ₑ ^ 2) atTop = 0) : x = y := by
  have he := (ENNReal.Tendsto.pow (n:=2) h.eNorm).liminf_eq
  have he' : ‖x - y‖ₑ ^ 2 = 0 := he.symm.trans hz
  simpa [sub_eq_zero] using he'

set_option maxHeartbeats 1200000 in
/-- Only one countable intersection per pair of versions and per allowed test. -/
theorem through_time [IsProbabilityMeasure P] [F.IsRightContinuous] (B : Integral P F T)
    (ha : ScalarAdapted B) (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (B.vector (drive A T b v) T))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (hallow : Allowed P T D c u v f) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t ≤ T, X t =ᵐ[P] state B D Q μ R b c u f t)
    (hY : ∀ t ≤ T, Y t =ᵐ[P] state B D Q μ R' b c v f t)
    (hx : ∀ᵐ ω ∂P, IsRightContinuousOn (fun t => X t ω) (Iic T))
    (hy : ∀ᵐ ω ∂P, IsRightContinuousOn (fun t => Y t ω) (Iic T)) :
    ∀ᵐ ω ∂P, ∀ t ≤ σ ω, X t ω = Y t ω := by
  have he := fields B ha Q hD hb hc hs hT hR hu hv
  have hgrid : ∀ᵐ ω ∂P, ∀ n i,
      X (tick T n i) ω = state B D Q μ R b c u f (tick T n i) ω ∧
      Y (tick T n i) ω = state B D Q μ R' b c v f (tick T n i) ω ∧
      (tick T n i ≤ σ ω → X (tick T n i) ω = Y (tick T n i) ω) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ?_
    have hi := tick_le T n i
    filter_upwards [hX _ hi,hY _ hi,deterministic B ha Q hd hD hb hc hs hT hR hu hv hf hm hi]
      with ω hx' hy' ht
    exact ⟨hx',hy',fun h => hx'.trans ((ht h).trans hy'.symm)⟩
  have hnoise := noise_liminf B ha Q hd hD hb hc hs hT hR hu hv hf hm
  have hdrift := drift_paths hd hf hm hD hc hu.1 hv.1 hallow he
  filter_upwards [hT,hR,hx,hy,hgrid,hnoise,hdrift] with ω hτ hρ hXr hYr hG hN hDft s hst
  rcases hst.eq_or_lt with hst|hst
  · subst s
    let r := fun n => roundUp T n (σ ω)
    have hr : Tendsto r atTop (𝓝 (σ ω)) := roundUp_tendsto hτ
    have hS := source_gap hd hD hf hm (R ω).toMeasure (R' ω).toMeasure hρ (le_roundUp hτ) hr
    have hV := hDft r (fun n => tick_le T n _) hr
    have hZ := (((right_grid hXr hτ).sub (right_grid hYr hτ)).sub hS).sub hV
    rw [sub_zero,sub_zero] at hZ
    refine endpoint_zero (z:=fun n => noiseGap B Q D b u v f (r n) ω) ?_ hN
    refine hZ.congr' (Eventually.of_forall fun n => ?_)
    have hh := hG n (bin n (σ ω))
    dsimp only [r,roundUp]
    rw [hh.1,hh.2.1,state,state,noiseGap]
    ring
  exact strictly_before hXr hYr hτ (fun n i => (hG n i).2.2) hst

/-- Full conclusion, including post-insertion values, on the original integral. -/
theorem stopped_linear_uniqueness [IsProbabilityMeasure P] [F.IsRightContinuous] (B : Integral P F T)
    (ha : ScalarAdapted B) (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (B.vector (drive A T b v) T)) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ M : ℝ, ∀ y, ‖f y‖ ≤ M) → Allowed P T D c u v f →
      (∀ t ≤ T, ∀ᵐ ω ∂P, t ≤ σ ω →
        state B D Q μ R b c u f t ω = state B D Q μ R' b c v f t ω) ∧
      ∀ X Y : ℝ≥0 → Ω → ℝ,
        (∀ t ≤ T, X t =ᵐ[P] state B D Q μ R b c u f t) →
        (∀ t ≤ T, Y t =ᵐ[P] state B D Q μ R' b c v f t) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) →
        ∀ᵐ ω ∂P, ∀ t ≤ σ ω, X t ω = Y t ω := by
  refine ⟨fields B ha Q hD hb hc hs hT hR hu hv,?_⟩
  rintro f hf ⟨M,hm⟩ hallow
  refine ⟨fun t ht => deterministic B ha Q hd hD hb hc hs hT hR hu hv hf hm ht,?_⟩
  intro X Y hX hY hx hy
  exact through_time B ha Q hd hD hb hc hs hT hR hu hv hf hm hallow hX hY
    (hx.mono fun _ hw => hw.isRightContinuous.isRightContinuousOn)
    (hy.mono fun _ hw => hw.isRightContinuous.isRightContinuousOn)

end Unified.LinearInputs16.Unique
