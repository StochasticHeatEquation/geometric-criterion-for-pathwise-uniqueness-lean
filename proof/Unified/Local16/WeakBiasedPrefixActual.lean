import Unified.Local16.BiasedPrefixClock
import Unified.Local16.MassChange
import DotBias6.WhiteLower
import DotBias6.Weak09
import DotBias6.WhiteTail

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
universe v

def growthMassExponent (α γ : ℝ) : ℝ := (3-α)/(2*(α-α*γ))+1/2

def whiteGrowthClock {Ω : Type*} [MeasurableSpace Ω] (ξ γ : ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (t : ℝ≥0) (w : Ω) : ℝ :=
  (∫⁻ s in Ioc 0 t, ∫⁻ y, ‖relative univ ξ γ X Y u v w s y‖ₑ ^ (2:ℝ) ∂volume
    ∂((volume : Measure ℝ).comap NNReal.toReal)).toReal

def stableGrowthClock {Ω : Type*} [MeasurableSpace Ω] (a : Stable.Index) (A : Set ℝ) (ξ γ : ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (t : ℝ≥0) (w : Ω) : ℝ :=
  (amplitudeClock a (relative A ξ γ X Y u v) 0 (min t 2) w).toReal

theorem stable_biased_prefix_clock_weak {a : Stable.Index} {γ δ B ε : ℝ}
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM a P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ} {A : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : a.val < 2 → Bornology.IsBounded A)
      (hFull : a.val = 2 → A = univ),
      let c : Scheme a.val := .regularized ξ hξ A hI hA hFull
      0 < d → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      MarkedPath D c γ μ X u → MarkedPath D c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      (Bias.law P (ratio X Y d) 2).real {w | B < massDifference X Y w (prefixTime J 0)} ≤ ε/2 →
      (Bias.law P (ratio X Y d) 2).real
        (clockPrefixGood (fun t w => massDifference X Y w t) (stableGrowthClock a A ξ γ X Y u v)
          J (growthMassExponent a.val γ) δ C)ᶜ ≤ ε := by
  have hc₁ := (log_constants a).1
  have hc₂ := hc₁.trans_le (log_constants a).2
  obtain ⟨C,hC,h⟩ := biased_prefix_clock_core (a := growthMassExponent a.val γ) (δ := δ)
    (c := c₁ a/c₂ a) (c₁ := c₁ a) (B := B) (div_pos hc₁ hc₂) hc₁ he
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F fc fr D X Y u v μ ν ξ d A J hξ hI hA hFull c hd hmass hx hy ho hb
  let Z := ratio X Y d
  let Q := Bias.law P Z 2
  let R := relative A ξ γ X Y u v
  let L := fun t => driftCorrected a Z R (min t 2)
  let K := stableGrowthClock a A ξ γ X Y u v
  have hM := hI.measurableSet
  have hmc : StableMassChange D X Y 2 Z Q R L K :=
    stable_mass_change_l28 hM (hA a.property.2) hξ ⟨hg,hg'⟩ (L28Jump.of_marked hM hx)
      (L28Jump.of_marked hM hy) ho hd hmass 2
  letI : IsProbabilityMeasure Q := hmc.probability
  have ml (t : ℝ≥0) : Measurable[F t] (L t) := (hmc.martingale.1 t).measurable
  have ma (t : ℝ≥0) : Measurable[F t] (K t) := by
    have e : K t = fun w => ((L t w)^2 - ((L t w)^2-c₂ a*K t w))/c₂ a := by
      funext w; field_simp; ring
    rw [e]
    exact (((ml t).pow_const 2).sub ((hmc.bracket.1 t).measurable)).div_const _
  refine h (Q := Q) (F := F) (L := L) (A := K) (R := log d) ml ma ?_
    (fun s t hs ht E hE z _ => hmc.tail s t hs ht E hE z) hb
  filter_upwards [hmc.lower] with w hw t ht
  obtain ⟨r,hr,hp⟩ := hw
  have pos := hr.trans_le (hp t ht).1
  have e := hmc.decomposition t ht w
  change log (massDifference X Y w t / d) = L t w + c₁ a*K t w at e
  rw [Real.log_div pos.ne' hd.ne'] at e
  exact ⟨pos,by linarith⟩

theorem white_biased_prefix_clock_weak_of_exp {γ δ B ε : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ} {J : ℕ} (hξ : 0 < ξ),
      let c : Scheme 2 := .regularized ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
      0 < d → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      WhitePath W c γ μ X u → WhitePath W c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      DotBias6.WhiteExponential (Bias.law P (ratio X Y d) 2) F
        (DotBias6.whiteLog univ ξ γ d X Y u v 2) (DotBias6.whiteClock univ ξ γ X Y u v 2) 2 →
      (Bias.law P (ratio X Y d) 2).real {w | B < massDifference X Y w (prefixTime J 0)} ≤ ε/2 →
      (Bias.law P (ratio X Y d) 2).real
        (clockPrefixGood (fun t w => massDifference X Y w t) (DotBias6.whiteClock univ ξ γ X Y u v 2)
          J (growthMassExponent 2 γ) δ C)ᶜ ≤ ε := by
  obtain ⟨C,hC,h⟩ := biased_prefix_clock_core (a := growthMassExponent 2 γ) (δ := δ) (c := 1/2)
    (c₁ := 1) (B := B) (by norm_num) one_pos he
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F fc fr W X Y u v μ ν ξ d J hξ c hd hmass hx hy ho inp hb
  let Q := Bias.law P (ratio X Y d) 2
  let L := DotBias6.whiteLog univ ξ γ d X Y u v 2
  let A := DotBias6.whiteClock univ ξ γ X Y u v 2
  obtain ⟨hm,hn,hi,hcad,hcon⟩ := DotBias6.white_ratio hx hy ho hd hmass
  letI : IsProbabilityMeasure Q := Bias.probability hm hn hi 2
  obtain ⟨hp,_,_,_,eq,_,_⟩ := DotBias6.white_clock_actual hx hy ho hd hmass 2
  have ma (t : ℝ≥0) : Measurable[F t] (A t) :=
    ((hp.measurable_pathEnergy (min t 2)).mono (F.mono (min_le_left t 2)) le_rfl).ennreal_toReal
  have ml (t : ℝ≥0) : Measurable[F t] (L t) :=
    (((hm.1 (min t 2)).measurable.mono (F.mono (min_le_left t 2)) le_rfl).log.sub (ma t))
  have tail := DotBias6.white_tail_conditional hx hy ho hd hmass 2 inp
  have hpos := Bias.positive hm hn hcad hi 2
  refine h (Q := Q) (F := F) (L := L) (A := A) (R := log d) ml ma ?_
    (fun s t hs ht E hE z _ => tail s t hs ht E hE z) hb
  filter_upwards [hpos] with w hw t ht
  obtain ⟨r,hr,hq⟩ := hw
  have hZ := hr.trans_le (hq t ht).1
  have pos : 0 < massDifference X Y w t := by
    change 0 < massDifference X Y w t / d at hZ
    exact (div_pos_iff.mp hZ).elim And.left (fun hh => (hd.not_gt hh.2).elim)
  have e := eq t ht w
  change log (massDifference X Y w t / d) = L t w+1*A t w at e
  rw [Real.log_div pos.ne' hd.ne'] at e
  exact ⟨pos,by linarith⟩

end Unified.Local16
#print axioms Unified.Local16.stable_biased_prefix_clock_weak
#print axioms Unified.Local16.white_biased_prefix_clock_weak_of_exp
#check @Unified.Local16.stable_biased_prefix_clock_weak
#check @Unified.Local16.white_biased_prefix_clock_weak_of_exp
