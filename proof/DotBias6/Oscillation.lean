import DotBias6.Gain

/-! No maximal moment of the likelihood is used. Stop at a relative
exit, then charge it to the actual stopped entropy increment. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {Z : ℝ≥0 → Ω → ℝ} {a b T : ℝ≥0} {θ : Ω → WithTop ℝ≥0} {E w : ℝ}

def osc (Z : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (d : ℝ) : Set Ω :=
  {ω | ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, d < |log (Z s ω) - log (Z t ω)|}

def exitGap (x y w : ℝ) := max (y - x * exp w) (x * exp (-w) - y)

theorem gap_test {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℝ) :
    (w < |log x - log y| → 0 < exitGap x y w) ∧
    (0 ≤ exitGap x y w → w ≤ |log x - log y|) := by
  have h₁ : y ≤ x * exp w ↔ log y ≤ log x + w := by
    conv_rhs => rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hx, Real.exp_log hy]
  have h₂ : x * exp (-w) ≤ y ↔ log x + -w ≤ log y := by
    conv_rhs => rw [← Real.exp_le_exp, Real.exp_add,Real.exp_log hx,Real.exp_log hy]
  constructor
  · intro h
    by_contra! h'
    obtain ⟨hu,hv⟩ := max_le_iff.mp h'
    have ha := h₁.mp (sub_nonpos.mp hu)
    have hb := h₂.mp (sub_nonpos.mp hv)
    exact h.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  · intro h
    by_contra! h'
    obtain ⟨hu,hv⟩ := abs_lt.mp h'
    apply h.not_gt
    apply max_lt
    · apply sub_neg.mpr
      have he := Real.exp_lt_exp.mpr (show log y < log x + w by linarith)
      rwa [Real.exp_add,Real.exp_log hx,Real.exp_log hy] at he
    · apply sub_neg.mpr
      have he := Real.exp_lt_exp.mpr (show log x + -w < log y by linarith)
      rwa [Real.exp_add,Real.exp_log hx,Real.exp_log hy] at he

theorem osc_price
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hθ : IsStoppingTime F θ) (hT : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0))
    (he : EntropyThrough (law P Z T) F Z θ E)
    (hab : a ≤ b) (hb : b ≤ T) (hw : 0 < w) :
    let Q := law P Z T
    Q.real (osc Z a b (2*w)) ≤
      (H Q Z θ b - H Q Z θ a) / price w + Q.real {ω | θ ω < (T : WithTop ℝ≥0)} := by
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  let V := fun t ω => exitGap (Z a ω) (Z t ω) w
  have hv (t) (hat : a ≤ t) : Measurable[F t] (V t) := by
    have hx := (hm.1 a).measurable.mono (F.mono hat) le_rfl
    have hy := (hm.1 t).measurable
    exact (hy.sub (hx.mul measurable_const)).max ((hx.mul measurable_const).sub hy)
  have hc' : ∀ᵐ ω ∂P, IsRightContinuous (fun t => V t ω) := by
    filter_upwards [hc] with ω h
    exact h.isRightContinuous.continuous_comp (g := fun y => exitGap (Z a ω) y w)
      (by unfold exitGap; fun_prop)
  let r := crossAt V a b 0
  have hr (ω) : r ω ∈ Icc a b := Function.hittingBtwn_mem_Icc hab
  let σ := cut θ a
  let τ := fun ω => min (r ω : WithTop ℝ≥0) (θ ω)
  have hs : IsStoppingTime F σ := cut_stop hθ a
  have ht : IsStoppingTime F τ := (first_stop hv hc' b 0).min hθ
  have hst : σ ≤ τ := fun ω => min_le_min (WithTop.coe_le_coe.mpr (hr ω).1) le_rfl
  have htθ : τ ≤ θ := fun _ => min_le_right ..
  have htr : τ ≤ cut θ b := fun ω => min_le_min (WithTop.coe_le_coe.mpr (hr ω).2) le_rfl
  have hprice := entropy_gain hm hn hc h0 hT he hs ht hst htθ hw
  have hu := means_order hm hn hc h0 hT he ht (cut_stop hθ b) htr (fun _ => min_le_right ..)
  have hbound : Q.real (excursion Z σ τ w) ≤ (H Q Z θ b - H Q Z θ a) / price w := by
    rw [le_div_iff₀ (price_pos hw),mul_comm]
    exact hprice.trans (sub_le_sub hu le_rfl)
  let B := {ω | θ ω < (T : WithTop ℝ≥0)}
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hsub : osc Z a b (2*w) ≤ᵐ[Q] excursion Z σ τ w ∪ B := by
    filter_upwards [hc'.filter_mono hac.ae_le,positive hm hn hc h0 T] with ω hv' hp hω
    by_cases h : θ ω < (T : WithTop ℝ≥0)
    · exact Or.inr h
    obtain ⟨c,hc₀,hc₁⟩ := hp
    have hz (s) (hs : s ≤ b) : 0 < Z s ω := hc₀.trans_le (hc₁ s (hs.trans hb)).1
    have hm' : ∃ t ∈ Icc a b, w < |log (Z a ω) - log (Z t ω)| := by
      by_contra! hh
      obtain ⟨s,hs,t,ht,hst⟩ := hω
      have hs' := abs_le.mp (hh s hs)
      have ht' := abs_le.mp (hh t ht)
      exact hst.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    obtain ⟨t,htt,hgap⟩ := hm'
    have hbig : 0 < V t ω := (gap_test (hz a hab) (hz t htt.2) w).1 hgap
    have hexit : 0 ≤ V (r ω) ω := by
      rcases (hr ω).2.eq_or_lt with hrb|hrb
      · have hrt : r ω ≤ t := Function.hittingBtwn_le_of_mem (f := fun s => V s ω)
          (A := Ioi 0) (t₁ := b) htt.1 hbig
        rw [hrt.antisymm (htt.2.trans_eq hrb.symm)]
        exact hbig.le
      · exact first_val hv' hrb
    have hT' := le_of_not_gt h
    have hσ : σ ω = (a : WithTop ℝ≥0) :=
      min_eq_left ((WithTop.coe_le_coe.mpr (hab.trans hb)).trans hT')
    have hτ : τ ω = (r ω : WithTop ℝ≥0) :=
      min_eq_left ((WithTop.coe_le_coe.mpr ((hr ω).2.trans hb)).trans hT')
    left
    change w ≤ |log (stoppedValue Z σ ω) - log (stoppedValue Z τ ω)|
    simp only [stoppedValue,hσ,hτ]
    exact (gap_test (hz a hab) (hz _ (hr ω).2) w).2 hexit
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add hbound le_rfl))

#print axioms osc_price
end DotBias6
