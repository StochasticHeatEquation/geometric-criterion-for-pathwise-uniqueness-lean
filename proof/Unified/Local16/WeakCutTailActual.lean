import Unified.Local16.WeakCutWhite
import Unified.Local16.WeakCutJump
import Unified.Local16.WeakCutWhiteBridge
import Unified.Local16.CutMassTail
import DotBias6.WhiteLower
import DotBias6.MarkedTwo

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable SHEUnified.Group11
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
universe v

theorem white_cut_mass_tail_weak {γ q B : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hq : 1 < q) (hqa : q < 2) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ}
      (hξ : 0 < ξ),
      let c : Scheme 2 := .regularized ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
      0 < d → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      WhitePath W c γ μ X u → WhitePath W c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      CutMassTailBound (Bias.law P (ratio X Y d) 2) F X Y q B C := by
  let L := WeakCutActual.bound 2 γ q B (Pair.whiteK q)
  have hL : L ≠ ∞ := WeakCutActual.bound_ne (by norm_num) le_rfl hg hg'
    (zero_lt_one.trans hq) B ENNReal.ofReal_ne_top
  refine ⟨L.toReal,ENNReal.toReal_nonneg,?_⟩
  intro Ω m P prob F fc fr W X Y u v μ ν ξ d hξ c hd he hx hy ho
  obtain ⟨hm,hn,hi,_,_⟩ := DotBias6.white_ratio hx hy ho hd he
  have ad := massDifference_adapted hx.data.adapted hy.data.adapted
  have cad := massDifference_cadlag hx.data.cadlag hy.data.cadlag
  have ex := WeakCutWhite.of_white hx
  have ey := WeakCutWhite.of_white hy
  intro r hr K hK
  have pK := (zero_lt_one.trans_le hB).trans hK
  have mom := (WeakCutActual.white hg hg' hq hqa hr rfl MeasurableSet.univ hξ ex ey ho B hB).2
  have hreal := cut_mass_tail_real hm hn hi ad cad hr pK hd hq hL mom
  have henn := cut_mass_tail_conditional hm hn hi ad cad hr pK hd hq mom
  filter_upwards [hreal,henn] with w a b hw
  refine ⟨a hw,?_⟩
  have ec : ENNReal.ofReal (2*K^(1-q))*L = ENNReal.ofReal (2*L.toReal*K^(1-q)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hL]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  exact (b hw).trans_eq ec

theorem jump_cut_mass_tail_weak {a : Stable.Index} {γ q B : ℝ}
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hq : 1 < q) (hqa : q < a.val) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM a P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ}
      {A : Set ℝ} (hξ : 0 < ξ) (hI : A.OrdConnected)
      (hA : a.val < 2 → Bornology.IsBounded A) (hFull : a.val = 2 → A = univ),
      let c : Scheme a.val := .regularized ξ hξ A hI hA hFull
      0 < d → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      MarkedPath D c γ μ X u → MarkedPath D c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      CutMassTailBound (Bias.law P (ratio X Y d) 2) F X Y q B C := by
  let L := WeakCutActual.bound a.val γ q B (Pair.jumpK a q)
  have hL : L ≠ ∞ := WeakCutActual.bound_ne a.property.1 a.property.2.le hg hg'
    (zero_lt_one.trans hq) B ENNReal.ofReal_ne_top
  refine ⟨L.toReal,ENNReal.toReal_nonneg,?_⟩
  intro Ω m P prob F fc fr D X Y u v μ ν ξ d A hξ hI hA hFull c hd he hx hy ho
  have hBnd := hA a.property.2
  have hM := hI.measurableSet
  have ex := L28Jump.of_marked hM hx
  have ey := L28Jump.of_marked hM hy
  have g := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hg
  have hu := regularized_root_l28 hM (hBnd.measure_lt_top (μ := volume)).ne hξ g hg' ex
  have hv := regularized_root_l28 hM (hBnd.measure_lt_top (μ := volume)).ne hξ g hg' ey
  have hm := ratio_martingale_l28 hBnd ex ey hu hv d
  have hn := ratio_nonneg ho hd
  have hi := ratio_initial_l28 ex ey hd he
  have ad := massDifference_adapted hx.data.adapted hy.data.adapted
  have cad := massDifference_cadlag hx.data.cadlag hy.data.cadlag
  intro r hr K hK
  have pK := (zero_lt_one.trans_le hB).trans hK
  have mom := (WeakCutActual.jump hg hg' hq hqa hr hBnd hM hξ ex ey ho B hB).2
  have hreal := cut_mass_tail_real hm hn hi ad cad hr pK hd hq hL mom
  have henn := cut_mass_tail_conditional hm hn hi ad cad hr pK hd hq mom
  filter_upwards [hreal,henn] with w a' b hw
  refine ⟨a' hw,?_⟩
  have ec : ENNReal.ofReal (2*K^(1-q))*L = ENNReal.ofReal (2*L.toReal*K^(1-q)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hL]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  exact (b hw).trans_eq ec
end Unified.Local16
#print axioms SHEUnified.Group11.WeakCutActual.white
#print axioms SHEUnified.Group11.WeakCutActual.jump
#print axioms Unified.Local16.white_cut_mass_tail_weak
#print axioms Unified.Local16.jump_cut_mass_tail_weak
#check @Unified.Local16.white_cut_mass_tail_weak
#check @Unified.Local16.jump_cut_mass_tail_weak
