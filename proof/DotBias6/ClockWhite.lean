import DotBias6.ThroughWhiteExp
import DotBias6.ActualPrefix
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
universe v

theorem white_clock_on_window {γ δ B ε : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ} {J : ℕ} (hξ : 0 < ξ),
      let c : Scheme 2 := .regularized ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
      0 < d → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      WhitePath W c γ μ X u → WhitePath W c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      (Bias.law P (ratio X Y d) 2).real {w | B < massDifference X Y w (prefixTime J 0)} ≤ ε/2 →
      (Bias.law P (ratio X Y d) 2).real
        (clockPrefixGood (fun t w => massDifference X Y w t) (DotBias6.whiteClock univ ξ γ X Y u v 2)
          J (growthMassExponent 2 γ) δ C)ᶜ ≤ ε := by
  obtain ⟨C,hC,h⟩ := biased_prefix_clock_core (a := growthMassExponent 2 γ) (δ := δ) (c := 1/2)
    (c₁ := 1) (B := B) (by norm_num) one_pos he
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F fc fr W X Y u v μ ν ξ d J hξ c hd hmass hx hy ho hb
  let Q := Bias.law P (ratio X Y d) 2
  let L := DotBias6.whiteLog univ ξ γ d X Y u v 2
  let A := DotBias6.whiteClock univ ξ γ X Y u v 2
  obtain ⟨hm,hn,hi,hcad,hcon⟩ := white_ratio_through hx hy ho hd hmass
  letI : IsProbabilityMeasure Q := white_probability_through hx hy ho hd hmass
  have hp : PredictableField F (whiteRelative univ ξ γ X Y u v) :=
    white_relative_pred MeasurableSet.univ hx hy
  have ma (t : ℝ≥0) : Measurable[F t] (A t) :=
    ((hp.measurable_pathEnergy (min t 2)).mono (F.mono (min_le_left t 2)) le_rfl).ennreal_toReal
  have ml (t : ℝ≥0) : Measurable[F t] (L t) :=
    ((hm.1 t).measurable.log.sub (ma t))
  have tail : WhiteTail Q F L A 2 :=
    white_tail_of_exponential (fun t => (ml t).mono (F.le _) le_rfl)
      (fun t => (ma t).mono (F.le _) le_rfl) (white_exponential_on_window hx hy ho hd hmass)
  have hpos := Bias.positive hm hn hcad hi 2
  rw [pinAt_law] at hpos
  refine h (Q := Q) (F := F) (L := L) (A := A) (R := log d) ml ma ?_
    (fun s t hs ht E hE z _ => tail s t hs ht E hE z) hb
  filter_upwards [hpos] with w hw t ht
  obtain ⟨r,hr,hq⟩ := hw
  have hZ := hr.trans_le (hq t ht).1
  have pos : 0 < massDifference X Y w t := by
    rw [pinAt_eq ht] at hZ
    change 0 < massDifference X Y w t / d at hZ
    exact (div_pos_iff.mp hZ).elim And.left (fun hh => (hd.not_gt hh.2).elim)
  have e : log (massDifference X Y w t / d) = L t w+1*A t w := by
    simp only [L,whiteLog,ratio,min_eq_left ht,A,one_mul,sub_add_cancel]
  rw [Real.log_div pos.ne' hd.ne'] at e
  exact ⟨pos,by linarith⟩

#print axioms white_clock_on_window
end DotBias6
