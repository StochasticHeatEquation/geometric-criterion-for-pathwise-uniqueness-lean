import Unified.DotTakeover.GroupSegmentL04
import Unified.DotTakeover.GroupSegmentPrefixProb

/- Ordered growth uses an order hypothesis only on [0,2]. The two small
   exceptional-event probabilities remain explicit on this route. -/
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

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ : ℝ} {X Y : Paths.Process Ω} {u y : Paths.Field Ω}

theorem cap_stable_clock {α : Stable.Index} {N : MarkedPRM α P F} {S : Set ℝ} :
    (fun t => accrued (.marked N) (relative S ξ γ X Y u y) (min t 2)) =
      stableGrowthClock α S ξ γ X Y u y := by
  funext t w
  unfold accrued stableGrowthClock
  rfl

theorem cap_white_clock {W : WhiteNoise P F} :
    (fun t => accrued (.white W) (relative univ ξ γ X Y u y) (min t 2)) =
      DotBias6.whiteClock univ ξ γ X Y u y 2 := by
  funext t w
  unfold accrued DotBias6.whiteClock realEnergy
  rfl

theorem cap_monotone (Z : Driver P F a) {R : Ω → ℝ≥0 → ℝ → ℝ} {w : Ω}
    (hf : charge a R 0 2 w < ∞) :
    Monotone (fun t => accrued Z R (min t 2) w) := by
  intro s t hst
  apply sub_nonneg.mp
  rw [accrued_increment Z (min_le_min_right 2 hst) (min_le_right t 2) hf]
  exact ENNReal.toReal_nonneg

end

/-- Uniform before the actual pair and the mesh. All applications of
    order to the solution paths are confined to [0,2]. -/
theorem physical_prefix_on_window {a γ C Cstart C₄ Cclock B ε : ℝ}
    (h : BiasedShift.Range a γ) (hC : 0 ≤ C)
    (hCs : 0 ≤ Cstart) (hC₄ : 0 ≤ C₄) (hCc : 0 ≤ Cclock) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
      [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F a}
      {X Y : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
      {π₀ : Measure ℝ} [IsProbabilityMeasure π₀] {ξ d δ : ℝ} {S : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hS : OrdConnected S) (hb : a < 2 → Bornology.IsBounded S)
      (hf : a = 2 → S = univ),
      let scheme : Scheme a := .regularized ξ hξ S hS hb hf
      let k := growthHeightExponent a γ
      let b := growthMassExponent a γ
      let Q := Bias.law P (ratio X Y d) 2
      let A := fun t => accrued Z (relative S ξ γ X Y u y) (min t 2)
      0 < d → (μ : Measure ℝ) = (ν : Measure ℝ) + ENNReal.ofReal d • π₀ →
      (∫⁻ z, fourthTest z ∂π₀) ≤ ENNReal.ofReal (C₄*(prefixScale J : ℝ)^2) →
      (∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair ν (100*s) ≤ ENNReal.ofReal (Cstart*s^k)) →
      SchemePath Z scheme γ μ X u → SchemePath Z scheme γ ν Y y →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      BiasedShift.CompensatedTail Z Q (BiasedShift.relativeScheme scheme γ X Y u y) C →
      Q.real (clockPrefixGood (fun t w => massDifference X Y w t) A J b δ Cclock)ᶜ ≤ ε/5 →
      Q.real (massExceeds X Y 0 (prefixTime J 0) B) ≤ ε/5 →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k b δ M)ᶜ ≤ ε := by
  have hc := BiasedShift.c_pos h
  have hp := BiasedShift.cPrime_pos h
  have hK := BiasedShift.K_pos h
  obtain ⟨e,he,he',hk,hep⟩ := segment_small_power hp hK
  let D := ENNReal.ofReal (price (unitCost (BiasedShift.resultC a γ C)
    (BiasedShift.cPrime a γ)) (BiasedShift.cPrime a γ) (4*e))
  have hD : D ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨M,hM,prob⟩ := prefix_probability_on_window.{z} (k:=growthHeightExponent a γ)
    (B:=B) hc hK he he' hk (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCs) hC₄ hCc hD hε
  refine ⟨M,hM,?_⟩
  intro Ω m P iP F fc fr Z X Y u y μ ν π₀ iπ ξ d δ S J hξ hS hb hf scheme k b Q A
    hd hμ four heat hx hy ho hTail hclock hmass
  have hgap := start_mass_gap hd hμ
  obtain ⟨hQ,hfin⟩ := clock_through_two hξ hS hb hf hx hy ho hd hgap
  letI : IsProbabilityMeasure Q := hQ
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have ux := path_data hx
  have uy := path_data hy
  have pos := mass_positive_on_window hx hy ho hd hgap
  have hn := normalized_heat_on_window hx hy ho hd
  have hi := initial_fourth_bound hd ac hμ ux.initial uy.initial four
  have hs := prefix_start_height_bound ac uy.initial hCs heat
  have mono : ∀ᵐ w ∂Q, Monotone (fun t => A t w) := hfin.mono fun _ hw => cap_monotone Z hw
  have hs₄ := l04_interval_fourth (J:=J) (e:=e) h hξ hS hb hf hx hy ho hd hgap
    hC hTail (by positivity) hep
  have hclk : ∀ t ≤ (2:ℝ≥0), ∀ w, accrued Z (relative S ξ γ X Y u y) t w = A t w := by
    intro t ht w
    dsimp only [A]
    rw [min_eq_left ht]
  have hseg := BiasSegmentGlue.fourth_clock_congr hclk hs₄
  exact prob (a:=b) (δ:=δ) (J:=J) ux.adapted uy.adapted ho ac hn pos hi hs mono hseg hclock hmass

end Unified.DotTakeover.Segment
