import Unified.DotTakeover.GroupSegmentObserve

/- Invoke L04's frozen prefix probability theorem on capped observations.
   The true equation is required only of the original paths by callers. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local17.Physical (FM)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
universe z

theorem prefix_probability_on_window {k c K e C₀ C₄ Cclock B ε : ℝ} {D : ℝ≥0∞}
    (hc : 0 < c) (hK : 0 < K) (he : 0 < e) (he' : e < 1) (hk : 2*K*e ≤ 1)
    (hC₀ : 0 ≤ C₀) (hC₄ : 0 ≤ C₄) (hCc : 0 ≤ Cclock) (hD : D ≠ ∞) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P Q : Measure Ω}
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
      {X Y : Paths.Process Ω} {A : ℝ≥0 → Ω → ℝ} {J : ℕ} {a δ : ℝ},
      Adapted F X → Adapted F Y →
      (∀ᵐ w ∂P, ∀ r ≤ 2, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ)) →
      Q ≪ P → NormalizedHeatInput Q F X Y →
      (∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t) →
      (∀ᵐ w ∂Q, Unified.Local16.normalized X Y 0 fourthTest w ≤ ENNReal.ofReal (C₄*(prefixScale J : ℝ)^2)) →
      (∀ᵐ w ∂Q, ∀ i ≤ J, biasLowHeight Y J k i 0 w ≤ C₀) →
      (∀ᵐ w ∂Q, Monotone (fun t => A t w)) →
      SegmentFourthInput Q F Y A J k c K e D →
      Q.real (clockPrefixGood (fun t w => massDifference X Y w t) A J a δ Cclock)ᶜ ≤ ε/5 →
      Q.real (massExceeds X Y 0 (prefixTime J 0) B) ≤ ε/5 →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  obtain ⟨C,hC,prob⟩ := bias_prefix_prob.{z} (B:=B) (k:=k) hc hK he he' hk
    hC₀ hC₄ hCc hD hε
  refine ⟨max C B,hC.trans (le_max_left _ _),?_⟩
  intro Ω m P Q iP iQ F fc X Y A J a δ hx hy ho ac hn hp h4 h0 hm hseg hcl hmass
  have hu := observed_adapted hx
  have hv := observed_adapted hy
  have hord := observed_order ho
  have hheat := observed_heat_input hn
  have hp' : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference (observedToTwo X) (observedToTwo Y) w t := by
    filter_upwards [hp] with w hw t ht
    rw [observed_mass ht]
    exact hw t ht
  have h4' : ∀ᵐ w ∂Q, Unified.Local16.normalized (observedToTwo X) (observedToTwo Y)
      0 fourthTest w ≤ ENNReal.ofReal (C₄*(prefixScale J : ℝ)^2) := by
    simpa only [normalized_observed (show (0:ℝ≥0) ≤ 2 from bot_le)] using h4
  have h0' : ∀ᵐ w ∂Q, ∀ i ≤ J, biasLowHeight (observedToTwo Y) J k i 0 w ≤ C₀ := by
    simpa only [observed_height (show (0:ℝ≥0) ≤ 2 from bot_le)] using h0
  have hcl' : Q.real (clockPrefixGood
      (fun t w => massDifference (observedToTwo X) (observedToTwo Y) w t)
      A J a δ Cclock)ᶜ ≤ ε/5 := by rw [observed_clock_good]; exact hcl
  have hmass' : Q.real (massExceeds (observedToTwo X) (observedToTwo Y)
      0 (prefixTime J 0) B) ≤ ε/5 := by rw [observed_exceeds]; exact hmass
  have raw := prob (a:=a) (δ:=δ) (J:=J) hu hv hord ac hheat hp' h4' h0' hm
    (observed_fourth hseg) hcl' hmass'
  have good : Q.real (biasPrefixGood (observedToTwo X) (observedToTwo Y)
      J k a δ (max C B))ᶜ ≤ ε :=
    (measureReal_mono (Set.compl_subset_compl.mpr
      (biasPrefixGood_upgrade (le_max_left C B) (le_max_right C B)))).trans raw
  have hfin := BiasPrefixScope.finite_profile_on_mesh (Q:=Q) (J:=J)
    (X:=observedToTwo X) (Y:=observedToTwo Y)
    (fun i hj => (profile_moment_sq hC₄ hu hv hord ac hheat hp' h4' hj).2.2)
  rw [← observed_physical_good]
  exact BiasPrefixScope.physical_good_complement good hp' hfin

end Unified.DotTakeover.Segment
