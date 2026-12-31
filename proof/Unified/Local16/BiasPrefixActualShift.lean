import Unified.Local16.BiasSegmentActual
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

theorem segment_small_power {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 2*K*e ≤ 1 ∧ 4*e < p := by
  let e := min (p/8) (min (1/2) (1/(4*K)))
  have he : 0 < e := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have h1 : e ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
  have h2 : e ≤ 1/(4*K) := (min_le_right ..).trans (min_le_right ..)
  have h3 : e ≤ p/8 := min_le_left ..
  have h4 := (le_div_iff₀ (by positivity : 0 < 4*K)).mp h2
  refine ⟨e,he,by linarith,by nlinarith,by linarith⟩

theorem stable_bias_prefix_weak_of_shift {α : Stable.Index} {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart)
    (hShift : Segment.UniformShift.{v} α.val γ) :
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
  obtain ⟨c,p,K,C,hc,hp,hK,hC,hs⟩ := Segment.uniform hShift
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

theorem white_bias_prefix_weak_of_shift {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart)
    (hShift : Segment.UniformShift.{v} 2 γ) :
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
  obtain ⟨c,p,K,C,hc,hp,hK,hC,hs⟩ := Segment.uniform hShift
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
#print axioms Unified.Local16.stable_bias_prefix_weak_of_shift
#print axioms Unified.Local16.white_bias_prefix_weak_of_shift
#check @Unified.Local16.stable_bias_prefix_weak_of_shift
#check @Unified.Local16.white_bias_prefix_weak_of_shift
