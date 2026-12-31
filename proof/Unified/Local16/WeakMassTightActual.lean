import Unified.Local16.WeakCutTailActual
import Unified.Local16.MassTightParams

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
universe v

theorem white_mass_tight_weak {γ ε : ℝ} (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (heps : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ}
      (hξ : 0 < ξ),
      let c : Scheme 2 := .regularized ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
      0 < d → d < 1 → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      WhitePath W c γ μ X u → WhitePath W c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Bias.law P (ratio X Y d) 2 (massExceeds X Y 0 2 K) ≤ ENNReal.ofReal ε := by
  obtain ⟨B,hB,hB'⟩ := bigCut (α := 2) (by norm_num) heps
  obtain ⟨C,hC,cut⟩ := white_cut_mass_tail_weak (q := 3/2) (B := B) hg hg' (by norm_num) (by norm_num) (by linarith)
  obtain ⟨K,hK,hK'⟩ := bigTail (q := 3/2) (C := C) (B := B) (by norm_num) heps
  refine ⟨K,by linarith,?_⟩
  intro Ω m P prob F fc fr W X Y u v μ ν ξ d hξ c hd hd' he hx hy ho
  let Q := Bias.law P (ratio X Y d) 2
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨hm,hn,hi,_,_⟩ := DotBias6.white_ratio hx hy ho hd he
  letI : IsProbabilityMeasure Q := Bias.probability hm hn hi 2
  have ad := massDifference_adapted hx.data.adapted hy.data.adapted
  have cad := massDifference_cadlag hx.data.cadlag hy.data.cadlag
  have con : ∀ᵐ w ∂P, Continuous (massDifference X Y w) := by
    have hmass := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
    filter_upwards [hx.data.gaussian rfl,hy.data.gaussian rfl] with w h k
    exact (hmass.comp h).sub (hmass.comp k)
  have jump : ∀ᵐ w ∂P, ∀ t > 0, Function.leftLim (massDifference X Y w) t ≤ massDifference X Y w t := by
    filter_upwards [con] with w h t ht
    haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    exact (leftLim_eq_of_tendsto (f := massDifference X Y w) h.continuousWithinAt).le
  have nonneg := (massDifference_nonneg ho).filter_mono ac.ae_le
  have hcut := cut hξ hd he hx hy ho
  obtain ⟨b,hb,hlo,hhi,_⟩ := typicalMassLevel hd hd' (p := fun _ => True) (ae_of_all _ fun _ => trivial)
  have hlog : 0 ≤ log (B/(2*(d*exp b))) := Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have os := continuous_no_overshoot (Q := Q) (X := X) (Y := Y) (con.filter_mono ac.ae_le)
    nonneg (hi.filter_mono ac.ae_le) hd hb hlog
  have os' : Q (firstOvershoot (ratio X Y d) 2 b (log (B/(2*(d*exp b))))) ≤
      ENNReal.ofReal (exp (-(2-1)*log (B/(2*(d*exp b))))) * Q (logHit (ratio X Y d) 2 b) := by
    rw [os]; exact zero_le
  exact (mass_tight_core ac ad cad jump nonneg hcut hd hb hlo hhi hB hK (by norm_num) os').trans
    (by have pB : 0 ≤ B/4 := by linarith
        have pK : 0 ≤ K := by linarith
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg pB _) (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg pK _))]
        exact ENNReal.ofReal_le_ofReal (by linarith))

theorem jump_mass_tight_weak {a : Stable.Index} {γ ε : ℝ}
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (heps : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM a P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ} {A : Set ℝ}
      (hξ : 0 < ξ) (hI : A.OrdConnected) (hA : a.val < 2 → Bornology.IsBounded A) (hFull : a.val = 2 → A = univ),
      let c : Scheme a.val := .regularized ξ hξ A hI hA hFull
      0 < d → d < 1 → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      MarkedPath D c γ μ X u → MarkedPath D c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      Bias.law P (ratio X Y d) 2 (massExceeds X Y 0 2 K) ≤ ENNReal.ofReal ε := by
  let q := (1+a.val)/2
  have hq : 1 < q := by dsimp [q]; linarith [a.property.1]
  have hqa : q < a.val := by dsimp [q]; linarith [a.property.1]
  obtain ⟨B,hB,hB'⟩ := bigCut a.property.1 heps
  obtain ⟨C,hC,cut⟩ := jump_cut_mass_tail_weak (B := B) hg hg' hq hqa (by linarith)
  obtain ⟨K,hK,hK'⟩ := bigTail (C := C) (B := B) hq heps
  refine ⟨K,by linarith,?_⟩
  intro Ω m P prob F fc fr D X Y u v μ ν ξ d A hξ hI hA hFull c hd hd' he hx hy ho
  let Q := Bias.law P (ratio X Y d) 2
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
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
  letI : IsProbabilityMeasure Q := Bias.probability hm hn hi 2
  have ad := massDifference_adapted hx.data.adapted hy.data.adapted
  have cad := massDifference_cadlag hx.data.cadlag hy.data.cadlag
  have jump := DotBias6.marked_no_down hx hy ho
  have nonneg := (massDifference_nonneg ho).filter_mono ac.ae_le
  have hcut := cut hξ hI hA hFull hd he hx hy ho
  have os := DotBias6.marked_first_overshoot_two hx hy ho hd he
  obtain ⟨b,hb,hlo,hhi,hos⟩ := typicalMassLevel hd hd' os
  have hlog : 0 ≤ log (B/(2*(d*exp b))) := Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  exact (mass_tight_core ac ad cad jump nonneg hcut hd hb hlo hhi hB hK a.property.1 (hos hb _ hlog)).trans
    (by have pB : 0 ≤ B/4 := by linarith
        have pK : 0 ≤ K := by linarith
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg pB _) (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg pK _))]
        exact ENNReal.ofReal_le_ofReal (by linarith))
end Unified.Local16
#print axioms Unified.Local16.white_mass_tight_weak
#print axioms Unified.Local16.jump_mass_tight_weak
#check @Unified.Local16.white_mass_tight_weak
#check @Unified.Local16.jump_mass_tight_weak
