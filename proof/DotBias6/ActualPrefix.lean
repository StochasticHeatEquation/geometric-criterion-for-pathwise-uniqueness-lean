import DotBias6.FourthInput
import Unified.DotTakeover.GroupSegmentPhysical
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local17.Physical (FM)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
open Unified.DotTakeover.Segment
universe z

theorem actual_stable_bias_prefix {α : Stable.Index} {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε :=
  stable_bias_prefix_physical_of_compensated hg hg' hδ hε hCm hC4 hCs
    (actual_uniform_prefix_input ⟨α.property.1,α.property.2.le,hg,hg'⟩)

theorem actual_white_bias_prefix {γ δ ε Cm C4 Cstart : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hCm : 0 ≤ Cm) (hC4 : 0 ≤ C4) (hCs : 0 ≤ Cstart) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
      Q.real (BiasPrefixScope.PhysicalGood X Y J k a δ C)ᶜ ≤ ε :=
  white_bias_prefix_physical_of_compensated hg hg' hδ hε hCm hC4 hCs
    (actual_uniform_prefix_input ⟨by norm_num,le_rfl,hg,hg'⟩)

theorem prefix_from_clock_and_mass {a γ Cstart C₄ Cclock B ε : ℝ}
    (h : BiasedShift.Range a γ)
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
      Q.real (clockPrefixGood (fun t w => massDifference X Y w t) A J b δ Cclock)ᶜ ≤ ε/5 →
      Q.real (massExceeds X Y 0 (prefixTime J 0) B) ≤ ε/5 →
      Q.real (BiasPrefixScope.PhysicalGood X Y J k b δ M)ᶜ ≤ ε := by
  obtain ⟨M,hM,hp⟩ := physical_prefix_on_window.{z} (B := B) h (DotBias6.tailFactor_nonneg a)
    hCs hC₄ hCc hε
  refine ⟨M,hM,?_⟩
  intro Ω m P iP F fc fr Z X Y u y μ ν π₀ iπ ξ d δ S J hξ hS hb hf scheme k b Q A
    hd hμ four heat hx hy ho hclock hmass
  have ht := window_compensated_tail (Z := Z) (hξ := hξ) (hS := hS) (hb := hb) (hf := hf)
    h hx hy ho hd (start_mass_gap hd hμ)
  exact hp (Z := Z) hξ hS hb hf hd hμ four heat hx hy ho ht hclock hmass

#print axioms actual_stable_bias_prefix
#print axioms actual_white_bias_prefix
#print axioms prefix_from_clock_and_mass
end DotBias6
