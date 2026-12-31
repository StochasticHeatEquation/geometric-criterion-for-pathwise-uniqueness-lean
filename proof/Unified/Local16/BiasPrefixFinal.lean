import DotBias6.UnifiedWindow
import Unified.Local16.BiasPrefixGoodMeas

/- Final original bias-prefix-proof. The physical window is [0,2].
The two exceptional estimates in the earlier conditional proof are now
derived from actual mass tightness, log-clock estimates and compensated
tail. No assertion of the continued equation after truncating observations
is required. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open Unified.DotTakeover.Segment
namespace BiasPrefixScope

theorem cap_cadlag_any {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E}
    (h : IsCadlag f) (T : ℝ≥0) : IsCadlag (fun t => f (min t T)) where
  isRightContinuous t := by
    change Tendsto (fun u => f (min u T)) (𝓝[>] t) (𝓝 (f (min t T)))
    rcases lt_or_ge t T with ht|ht
    · rw [min_eq_left ht.le]
      refine (h.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with u hu
      exact congrArg f (min_eq_left (show u < T from hu).le).symm
    · rw [min_eq_right ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s:=Ioi t)] with u hu
      exact congrArg f (min_eq_right (ht.trans (show t < u from hu).le)).symm
  tendsto_nhdsLT t := by
    rcases le_or_gt t T with ht|ht
    · obtain ⟨x,hx⟩ := h.tendsto_nhdsLT t
      refine ⟨x,hx.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s:=Iio t)] with u hu
      exact congrArg f (min_eq_left ((show u < t from hu).le.trans ht)).symm
    · refine ⟨f T,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with u hu
      exact congrArg f (min_eq_right (show T < u from hu).le).symm

theorem good_meas_on_window {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {X Y : Paths.Process Ω} {J : ℕ} {k a δ C : ℝ}
    (hx : Adapted F X) (hy : Adapted F Y)
    (cx : ∀ᵐ w ∂P, IsCadlag (fun t => X t w))
    (cy : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w))
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) :
    MeasurableSet (biasPrefixGood X Y J k a δ C) := by
  rw [← observed_bias_good]
  exact good_meas (observed_adapted hx) (observed_adapted hy)
    (cx.mono fun w hw => cap_cadlag_any hw 2) (cy.mono fun w hw => cap_cadlag_any hw 2)
    (observed_order ho)

/-- Explicit expansion of the original simultaneous success event.
The continuous-time supremum condition has exactly its pointwise
meaning, including both endpoints; no rational-time restriction. -/
theorem good_iff_original {Ω : Type*} {X Y : Paths.Process Ω}
    {J : ℕ} {k a δ C : ℝ} {w : Ω} :
    w ∈ biasPrefixGood X Y J k a δ C ↔
      (∀ t : ℝ≥0, t ≤ prefixTime J 0 → massDifference X Y w t ≤ C) ∧
      (∀ n, 1 ≤ n → n ≤ J →
        (∑ i ∈ Finset.Ioc 0 n, (profileMoment X Y J i w +
          log (1+biasLowHeight Y J k i (prefixTime J i) w))) ≤
          C*(n+1+prefixPenalty (fun t w => massDifference X Y w t) J a δ w)) := by
  constructor
  · rintro ⟨hm,hp⟩
    refine ⟨fun t ht => le_of_not_gt (fun hg => hm ⟨t,⟨zero_le,ht⟩,hg⟩),hp⟩
  · rintro ⟨hm,hp⟩
    refine ⟨?_,hp⟩
    rintro ⟨t,ht,hg⟩
    exact hg.not_ge (hm t ht.2)

end BiasPrefixScope
universe z

/-- Literal probability conclusion of the original bias-prefix lemma;
the initial upper mass, fourth moment and lower-start heat bound are
uniform constants. The original lower bound on d is not needed beyond
strict positivity. No mass-error or segment-tail hypotheses remain. -/
theorem actual_bias_prefix_original {α γ δ ε Cm C4 Cstart : ℝ}
    (h : BiasedShift.Range α γ) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
      [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F α}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {A : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : α < 2 → Bornology.IsBounded A)
      (hFull : α = 2 → A = univ),
      let scheme : Scheme α := .regularized ξ hξ A hI hA hFull
      let a := growthMassExponent α γ
      let k := growthHeightExponent α γ
      let Q := Bias.law P (ratio X Y d) 2
      J₀ ≤ J → 0 < d → d ≤ Cm*(prefixScale J : ℝ)^a →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      SchemePath Z scheme γ μ X u → SchemePath Z scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      MeasurableSet (biasPrefixGood X Y J k a δ C) ∧
      Q.real (biasPrefixGood X Y J k a δ C)ᶜ ≤ ε ∧
      1-ε ≤ Q.real (biasPrefixGood X Y J k a δ C) ∧
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  obtain ⟨J₀,C,hC,hp⟩ := DotBias6.bias_prefix_on_window.{z} h hδ hε hCm hC4 hCs
  refine ⟨J₀,C,hC,?_⟩
  intro Ω m P pr F fc fr Z X Y u v μ ν pi0 iπ ξ d A J hξ hI hA hFull scheme a k Q
    hj hd hmass hμ four heat hx hy ho
  have hphys := hp (Z:=Z) (J:=J) hξ hI hA hFull hj hd hmass hμ four heat hx hy ho
  have hgap := start_mass_gap hd hμ
  letI : IsProbabilityMeasure Q := (clock_through_two hξ hI hA hFull hx hy ho hd hgap).1
  have ux := path_data hx
  have uy := path_data hy
  have hm := BiasPrefixScope.good_meas_on_window (J:=J) (k:=k) (a:=a) (δ:=δ) (C:=C)
    ux.adapted uy.adapted ux.cadlag uy.cadlag ho
  have hsub : BiasPrefixScope.PhysicalGood X Y J k a δ C ⊆ biasPrefixGood X Y J k a δ C := by
    intro w hw
    exact hw.1
  have he : Q.real (biasPrefixGood X Y J k a δ C)ᶜ ≤ ε :=
    (measureReal_mono (Set.compl_subset_compl.mpr hsub)).trans hphys
  exact ⟨hm,he,BiasPrefixScope.good_probability he,hphys⟩

end Unified.Local16

#print axioms Unified.Local16.BiasPrefixScope.cap_cadlag_any
#print axioms Unified.Local16.BiasPrefixScope.good_meas_on_window
#print axioms Unified.Local16.BiasPrefixScope.good_iff_original
#print axioms Unified.Local16.actual_bias_prefix_original
#print axioms DotBias6.bias_prefix_on_window
#check @Unified.Local16.actual_bias_prefix_original
#check @DotBias6.bias_prefix_on_window
