import DotBias6.RateWindow
import DotBias6.ClockWhite
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
universe v

theorem stable_clock_on_window {a : Stable.Index} {γ δ B ε : ℝ}
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM a P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ} {A : Set ℝ} {J : ℕ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : a.val < 2 → Bornology.IsBounded A)
      (hFull : a.val = 2 → A = univ),
      let c : Scheme a.val := .regularized ξ hξ A hI hA hFull
      0 < d → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      MarkedPath D c γ μ X u → MarkedPath D c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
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
  have hx' := L28Jump.of_marked hM hx
  have hy' := L28Jump.of_marked hM hy
  have hmc := mass_bias_on_window hM (hA a.property.2) hξ ⟨hg,hg'⟩ hx' hy' ho hd hmass
  letI : IsProbabilityMeasure Q := hmc.1
  have ma (t : ℝ≥0) : Measurable[F t] (K t) :=
    ((clock_adapted (relative_driver_pred_l28 hM hx' hy') a (min t 2)).mono
      (F.mono (min_le_left t 2)) le_rfl).ennreal_toReal
  have ml (t : ℝ≥0) : Measurable[F t] (L t) := by
    have mZ : Measurable[F t] (Z (min t 2)) :=
      (((massDifference_adapted hx.data.adapted hy.data.adapted (min t 2)).div_const d).mono
        (F.mono (min_le_left t 2)) le_rfl)
    exact mZ.log.sub (measurable_const.mul (ma t))
  refine h (Q := Q) (F := F) (L := L) (A := K) (R := log d) ml ma ?_ ?_ hb
  · filter_upwards [hmc.2.1] with w hw t ht
    obtain ⟨r,hr,hp⟩ := hw
    have pos := hr.trans_le (hp t ht).1
    have e : log (massDifference X Y w t / d) = L t w + c₁ a*K t w := by
      simp only [L,driftCorrected,Z,R,ratio,K,stableGrowthClock,min_eq_left ht,sub_add_cancel]
    rw [Real.log_div pos.ne' hd.ne'] at e
    exact ⟨pos,by linarith⟩
  · intro s t hs ht E hE z _
    have ht' := marked_source_tail_on_window hM (hA a.property.2) hξ ⟨hg,hg'⟩ hx' hy' ho hd hmass
      hs ht hE z
    simpa only [L,K,stableGrowthClock,min_eq_left ht,min_eq_left (hs.trans ht)] using ht'

#print axioms stable_clock_on_window
end DotBias6
