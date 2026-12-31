import Unified.Local16.MassTightCore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

theorem typicalMassLevel {d : ℝ} (hd : 0 < d) (hd' : d < 1) {p : ℝ → Prop}
    (h : ∀ᵐ b ∂volume, p b) :
    ∃ b, 0 < b ∧ 1 ≤ d*exp b ∧ d*exp b ≤ 2 ∧ p b := by
  have h₁ : 0 < 1/d := by positivity
  have h₂ : 0 < 2/d := by positivity
  have e : log (1/d) < log (2/d) := (Real.log_lt_log_iff h₁ h₂).mpr (div_lt_div_of_pos_right (by norm_num) hd)
  obtain ⟨b,hb,hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr e)).ne' (ae_restrict_of_ae h)
  have p₁ : 0 < log (1/d) := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  refine ⟨b,p₁.trans hb.1,?_,?_,hp⟩
  · have h' := Real.exp_le_exp.mpr hb.1.le
    rw [Real.exp_log h₁] at h'
    exact (div_le_iff₀ hd).mp h' |>.trans_eq (mul_comm _ _)
  · have h' := Real.exp_le_exp.mpr hb.2.le
    rw [Real.exp_log h₂] at h'
    simpa [mul_comm] using (le_div_iff₀ hd).mp h'

theorem bigCut {α ε : ℝ} (ha : 1 < α) (he : 0 < ε) :
    ∃ B : ℝ, 4 < B ∧ (B/4)^(1-α) < ε/2 := by
  have h := tendsto_rpow_neg_atTop (show 0 < α-1 by linarith)
  have hv : ∀ᶠ b : ℝ in atTop, b ^ (1-α) < ε/2 := by
    convert h.eventually (gt_mem_nhds (by linarith : 0 < ε/2)) using 2 <;> ring
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hv.and (eventually_gt_atTop (1:ℝ)))
  have h' := hb b le_rfl
  refine ⟨4*b,by linarith [h'.2],?_⟩
  simpa using h'.1

theorem bigTail {q C B ε : ℝ} (hq : 1 < q) (he : 0 < ε) :
    ∃ K : ℝ, B < K ∧ 2*C*K^(1-q) < ε/2 := by
  have h := tendsto_rpow_neg_atTop (show 0 < q-1 by linarith)
  have hv : Tendsto (fun x : ℝ => 2*C*x^(1-q)) atTop (𝓝 0) := by
    convert h.const_mul (2*C) using 2 <;> ring
  have e := hv.eventually (gt_mem_nhds (by linarith : 0 < ε/2))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (e.and (eventually_gt_atTop B))
  exact ⟨K,(hK K le_rfl).2,(hK K le_rfl).1⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} {X Y : Paths.Process Ω}
    {d b B α : ℝ}

theorem continuous_no_overshoot
    (cont : ∀ᵐ w ∂Q, Continuous (massDifference X Y w))
    (nonneg : ∀ᵐ w ∂Q, ∀ t, 0 ≤ massDifference X Y w t)
    (ini : ∀ᵐ w ∂Q, ratio X Y d 0 w = 1)
    (hd : 0 < d) (hb : 0 < b) (hw : 0 ≤ log (B/(2*(d*exp b)))) :
    Q (firstOvershoot (ratio X Y d) 2 b (log (B/(2*(d*exp b))))) = 0 := by
  apply le_antisymm _ zero_le
  rw [← measure_empty (μ := Q)]
  apply measure_mono_ae
  filter_upwards [cont,nonneg,ini] with w hc hn hi h
  obtain ⟨t,ht,pre,hov⟩ := h
  have pt : 0 < t := by
    by_contra! e
    rw [nonpos_iff_eq_zero.mp e,hi,Real.log_one] at hov
    linarith
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,pt⟩
  have prior (s : ℝ≥0) (hs : s < t) : massDifference X Y w s ≤ d*exp b := by
    by_cases hz : massDifference X Y w s = 0
    · rw [hz]; positivity
    · have h' := (Real.log_lt_iff_lt_exp (div_pos (lt_of_le_of_ne (hn s) (Ne.symm hz)) hd)).mp (pre s hs)
      exact ((div_lt_iff₀ hd).mp h').le.trans_eq (mul_comm _ _)
  have hleft : massDifference X Y w t ≤ d*exp b :=
    le_of_tendsto (show Tendsto (massDifference X Y w) (𝓝[<] t) (𝓝 (massDifference X Y w t)) from hc.continuousWithinAt) (eventually_mem_nhdsWithin.mono prior)
  have pos : 0 < ratio X Y d t w := by
    rcases (div_nonneg (hn t) hd.le).eq_or_lt with e|e
    · change 0 = ratio X Y d t w at e
      rw [← e,Real.log_zero] at hov; linarith
    · exact e
  have big := (Real.lt_log_iff_exp_lt pos).mp hov
  have lt := (Real.exp_le_exp.mpr (show b ≤ b + log (B/(2*(d*exp b))) by linarith)).trans_lt big
  have h' := (lt_div_iff₀ hd).mp lt
  rw [mul_comm] at h'
  exact False.elim (hleft.not_gt h')

end Unified.Local16
#print axioms Unified.Local16.typicalMassLevel
#print axioms Unified.Local16.bigCut
#print axioms Unified.Local16.bigTail
#print axioms Unified.Local16.continuous_no_overshoot
