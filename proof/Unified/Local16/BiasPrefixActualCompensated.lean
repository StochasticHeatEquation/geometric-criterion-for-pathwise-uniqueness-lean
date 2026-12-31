import Unified.Local16.BiasPrefixActualShift
import Unified.DotTakeover.GroupSegmentFromL05
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open Unified.DotTakeover
universe v

/-- The sole upstream analytic input, identical to the quantified premise of
L25 v5 uniform_of_compensated. The tail constant precedes all physical
choices, including the Hilbert interval. No segment-tail or exponent
conclusion is assumed here. -/
def UniformCompensatedInput (α γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Type v) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (Z : Driver P F α) (ν : FiniteMeasure ℝ) (d : ℝ), 0 < d →
      ∀ (πzero : ProbabilityMeasure ℝ) (μ : FiniteMeasure ℝ),
        (μ : Measure ℝ) = (ν : Measure ℝ) + ENNReal.ofReal d • (πzero : Measure ℝ) →
        ∀ (ξ : ℝ) (hξ : 0 < ξ) (S : Set ℝ) (hS : OrdConnected S)
          (hb : α < 2 → Bornology.IsBounded S) (hf : α = 2 → S = univ)
          (X Y : Paths.Process Ω) (u y : Paths.Field Ω),
          SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u →
          SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y →
          (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
          Unified.BiasedShift.CompensatedTail Z (Segment.biased P X Y d)
            (Unified.BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C

/-- Direct L25 actual uniform segment bridge, preserving the quantified
constant and the identical original regularized law. -/
theorem compensated_uniform_segments {α γ : ℝ}
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (h : UniformCompensatedInput.{v} α γ) : Segment.UniformSegments.{v} α γ := by
  obtain ⟨C,hC,hTail⟩ := h
  exact Segment.uniform_of_compensated ha ha' hg hg' hC hTail

theorem stable_bias_prefix_weak_of_compensated {α : Stable.Index} {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart)
    (hComp : UniformCompensatedInput.{v} α.val γ) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM α P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {A : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : α.val < 2 → Bornology.IsBounded A)
      (hFull : α.val = 2 → A = univ),
      let scheme : Scheme α.val := .regularized ξ hξ A hI hA hFull
      let a := growthMassExponent α.val γ
      let k := growthHeightExponent α.val γ
      let Q := Bias.law P (ratio X Y d) 2
      J₀ ≤ J → 0 < d → d ≤ Cm*(prefixScale J : ℝ)^a →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      MarkedPath D scheme γ μ X u → MarkedPath D scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (biasPrefixGood X Y J k a δ C)ᶜ ≤ ε := by
  have hSeg := compensated_uniform_segments α.property.1 α.property.2.le hg hg' hComp
  obtain ⟨c,p,K,C,hc,hp,hK,hC,hs⟩ := hSeg
  obtain ⟨e,he,he',hk,hep⟩ := segment_small_power hp hK
  have h4e : 0 < 4*e := by positivity
  let D₄ := ENNReal.ofReal (Segment.price (Segment.unitCost C p) p (4*e))
  have hD : D₄ ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨J₀,Cp,hCp,hpref⟩ := stable_bias_prefix_weak_of_segment (δ:=δ) (ε:=ε) hg hg' hδ hε hCm hC4 hCs hc hK he he' hk hD
  refine ⟨J₀,Cp,hCp,?_⟩
  intro Ω m P pr F fc fr D X Y u v μ ν pi0 ppi ξ d A J hξ hI hA hFull scheme a' k' Q hJ hd hdub starts four heat hx hy ho
  have hmass := start_mass_gap hd starts
  let πzero : ProbabilityMeasure ℝ := ⟨pi0,ppi⟩
  have hseg := hs Ω P F (.marked D) ν d hd πzero μ starts ξ hξ A hI hA hFull X Y u v hx hy ho
  have hseg' := BiasSegmentGlue.actual_fourth (J:=J) (Z:=.marked D) (hξ:=hξ) (hI:=hI) (hA:=hA) (hF:=hFull) hx hy ho hd hmass h4e hep (hseg.2.2 J)
  have hseg'' := BiasSegmentGlue.fourth_clock_congr (B' := stableGrowthClock α A ξ γ X Y u v)
    (fun t ht w => BiasSegmentGlue.stable_accrued_eq (D:=D) t ht w) hseg'
  exact hpref hξ hI hA hFull hJ hd hdub starts four heat hx hy ho hseg''

theorem white_bias_prefix_weak_of_compensated {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart)
    (hComp : UniformCompensatedInput.{v} 2 γ) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
      {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {ξ d : ℝ} {J : ℕ} (hξ : 0 < ξ),
      let scheme : Scheme 2 := .regularized ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
      let a := growthMassExponent 2 γ
      let k := growthHeightExponent 2 γ
      let Q := Bias.law P (ratio X Y d) 2
      J₀ ≤ J → 0 < d → d ≤ Cm*(prefixScale J : ℝ)^a →
      (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0 →
      (∫⁻ y, fourthTest y ∂pi0) ≤ ENNReal.ofReal (C4*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      WhitePath W scheme γ μ X u → WhitePath W scheme γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Q.real (biasPrefixGood X Y J k a δ C)ᶜ ≤ ε := by
  have hSeg := compensated_uniform_segments (by norm_num : 1 < (2:ℝ)) le_rfl hg hg' hComp
  obtain ⟨c,p,K,C,hc,hp,hK,hC,hs⟩ := hSeg
  obtain ⟨e,he,he',hk,hep⟩ := segment_small_power hp hK
  have h4e : 0 < 4*e := by positivity
  let D₄ := ENNReal.ofReal (Segment.price (Segment.unitCost C p) p (4*e))
  have hD : D₄ ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨J₀,Cp,hCp,hpref⟩ := white_bias_prefix_weak_of_segment_exp (δ:=δ) (ε:=ε) hg hg' hδ hε hCm hC4 hCs hc hK he he' hk hD
  refine ⟨J₀,Cp,hCp,?_⟩
  intro Ω m P pr F fc fr W X Y u v μ ν pi0 ppi ξ d J hξ scheme a' k' Q hJ hd hdub starts four heat hx hy ho
  have hmass := start_mass_gap hd starts
  let πzero : ProbabilityMeasure ℝ := ⟨pi0,ppi⟩
  have hseg := hs Ω P F (.white W) ν d hd πzero μ starts ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl) X Y u v hx hy ho
  have hseg' := BiasSegmentGlue.actual_fourth (J:=J) (Z:=.white W) (hξ:=hξ) (hI:=ordConnected_univ) (hA:=fun h => (lt_irrefl _ h).elim) (hF:=fun _ => rfl) hx hy ho hd hmass h4e hep (hseg.2.2 J)
  have hseg'' := BiasSegmentGlue.fourth_clock_congr (B' := DotBias6.whiteClock univ ξ γ X Y u v 2)
    (fun t ht w => BiasSegmentGlue.white_accrued_eq (W:=W) t ht w) hseg'
  exact hpref hξ hJ hd hdub starts four heat hx hy ho (DotBias6.white_exponential hx hy ho hd hmass 2) hseg''

end Unified.Local16
#print axioms Unified.Local16.compensated_uniform_segments
#print axioms Unified.Local16.stable_bias_prefix_weak_of_compensated
#print axioms Unified.Local16.white_bias_prefix_weak_of_compensated
#check @Unified.Local16.stable_bias_prefix_weak_of_compensated
#check @Unified.Local16.white_bias_prefix_weak_of_compensated
