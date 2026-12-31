import DotBias6.ActualPrefix
open MeasureTheory ProbabilityTheory Set Filter Topology Real SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable Unified.Stable.Laplace Unified.BridgeScale
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d c : ℝ} {s t T : ℝ≥0} {B : Set Ω}
  [F.IsComplete P] [F.IsRightContinuous]

/-- Scalar gap identities used by the fractional drift estimate.
Only the scalar identities will be extended to the right of the terminal time. -/
structure GapInput (D : MarkedPRM a P F) (A : Set ℝ) (ξ γ : ℝ)
    (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω) : Prop where
  mart : Martingale (fun t w => massDifference X Y w t) F P
  nonneg : ∀ᵐ w ∂P, ∀ t, 0 ≤ massDifference X Y w t
  x0 : ∀ᵐ w ∂P, X 0 w = μ
  y0 : ∀ᵐ w ∂P, Y 0 w = ν
  equation : Compensated D (driver (positiveGap A ξ γ u v)) (gapNoise X Y μ ν)
  pred : MarkedPredictable F (driver (relative A ξ γ X Y u v))
  current : ∀ t : ℝ≥0, 0 < t → ∀ᵐ w ∂P, leftGap X Y (t,w) = massDifference X Y w t

theorem gap_laplace_of_input (g : GapInput D A ξ γ μ ν X Y u v) (hc : 0 ≤ c) :
    let Z := gapTransform a (positiveGap A ξ γ u v) (gapNoise X Y μ ν) c
    Martingale Z F P ∧
    (∀ᵐ ω ∂P, ∀ t, 0 < Z t ω ∧ Z t ω ≤ Real.exp (c * ((μ.mass : ℝ) - (ν.mass : ℝ)))) ∧
    ∀ t (B : Set Ω), MeasurableSet[F 0] B → (∫ ω in B, Z t ω ∂P) = P.real B := by
  intro Z
  let H := positiveGap A ξ γ u v
  let I := gapNoise X Y μ ν
  let d := (μ.mass : ℝ) - (ν.mass : ℝ)
  have hi : Compensated D (driver H) I := g.equation
  have hh (ω s y) : 0 ≤ H ω s y := le_max_right ..
  have hn (z) : 0 ≤ c * driver H z := mul_nonneg hc (mul_nonneg (hh _ _ _) (le_max_right ..))
  have hb : ∀ᵐ ω ∂P, ∀ t, -(c * I t ω) ≤ c*d := by
    filter_upwards [g.nonneg] with ω hw t
    have h : 0 ≤ massDifference X Y ω t := by simpa only [ratio,div_one] using hw t
    change -(c * (massDifference X Y ω t - d)) ≤ c*d
    rw [mul_sub,neg_sub]
    exact sub_le_self _ (mul_nonneg hc h)
  let L := Laplace.density a (fun z => c * driver H z) (fun t ω => c * I t ω)
  obtain ⟨hm,h₀⟩ := bounded_laplace (hi.mul c) hn hb
  have he (t) : L t =ᵐ[P] Z t := by
    filter_upwards [driver_area hc hh (signed_driver_section hi.predictable) (hi.mul c) t]
      with ω hw
    exact congrArg (fun r => Real.exp (-(c * I t ω) - r)) hw
  have ha (t) : Measurable[F t] (Z t) := by
    intro S hS
    apply Filtration.IsComplete.measurableSet_of_ae_eq ((hm.1 t).measurable hS) (μ := P)
    filter_upwards [he t] with ω hw
    change Z t ω ∈ S ↔ L t ω ∈ S
    rw [hw]
  refine ⟨hm.congr (fun t => (ha t).stronglyMeasurable) he,?_,?_⟩
  · filter_upwards [hb] with ω hw t
    exact ⟨Real.exp_pos _,Real.exp_le_exp.mpr ((sub_le_self _
      (mul_nonneg (Real.rpow_nonneg hc _) ENNReal.toReal_nonneg)).trans (hw t))⟩
  · intro t B hB
    exact (integral_congr_ae (ae_restrict_of_ae (he t).symm)).trans (h₀ t B hB)


theorem gap_generator_of_input (g : GapInput D A ξ γ μ ν X Y u v) (hc : 0 ≤ c)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a (positiveGap A ξ γ u v)
    let U := gapTest X Y c
    (∫⁻ ω in B, U t ω ∂P) = (∫⁻ ω in B, U s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, U r ω * ENNReal.ofReal (c^a.val * (f (r,ω)).toReal)
        ∂P ∂timeMeasure := by
  intro f U
  let H := positiveGap A ξ γ u v
  let I := gapNoise X Y μ ν
  let Z := gapTransform a H I c
  let d := (μ.mass : ℝ) - (ν.mass : ℝ)
  let k := ENNReal.ofReal (Real.exp (-(c*d)))
  have hi := g.equation
  obtain ⟨hm,hn,_⟩ := gap_laplace_of_input g hc
  have hz : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    filter_upwards [g.x0,g.y0] with ω h k
    simp [Z,gapTransform,I,gapNoise,massDifference,amplitudeClock,h,k]
  have hfin : ∀ᵐ ω ∂P, cum (fun r => f (r,ω)) t < ∞ := by
    filter_upwards [hi.localCost t] with ω hw
    change amplitudeClock a H 0 t ω < ∞
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hw
  have hf : Measurable[F.predictable] f := rate_predictable a hi.predictable
  let V := fun r ω => ENNReal.ofReal (Z r ω) * clockE f (c^a.val) (r,ω)
  have he : (∫⁻ ω in B, V t ω ∂P) = (∫⁻ ω in B, V s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, V r ω * ENNReal.ofReal (c^a.val * (f (r,ω)).toReal)
        ∂P ∂timeMeasure :=
    unwind hm (hn.mono fun _ h r => (h r).1.le) hz hst hB hf (Real.rpow_nonneg hc _) hfin
  have hk : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hv (r ω) : k * V r ω = U r ω := by
    change ENNReal.ofReal (Real.exp (-(c*d))) *
      (ENNReal.ofReal (Real.exp (-(c * (massDifference X Y ω r - d)) -
        c ^ a.val * (amplitudeClock a H 0 r ω).toReal)) *
       ENNReal.ofReal (Real.exp (c ^ a.val * (amplitudeClock a H 0 r ω).toReal))) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,← Real.exp_add]
    unfold U gapTest
    congr 2
    ring
  have h := congrArg (k * ·) he
  simp only [mul_add,← lintegral_const_mul' _ _ hk,← mul_assoc,hv] at h
  exact h


theorem fraction_generator_of_input (g : GapInput D A ξ γ μ ν X Y u v)
    {s t : ℝ≥0} {B : Set Ω} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a (positiveGap A ξ γ u v)
    let M := fun r ω => massDifference X Y ω r
    ENNReal.ofReal (fracNorm q) * (∫⁻ ω in B, ENNReal.ofReal ((M s ω)^q) ∂P) =
      ENNReal.ofReal (fracNorm q) * (∫⁻ ω in B, ENNReal.ofReal ((M t ω)^q) ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, fracPrice a q (leftGap X Y (r,ω)) *
        ENNReal.ofReal (f (r,ω)).toReal ∂P ∂timeMeasure := by
  intro f M
  have hm : Martingale M F P := g.mart
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    exact g.nonneg
  have hme (r) := (hm.1 r).measurable.mono (F.le r) le_rfl
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred (Z := M) (F := F) (fun r => (hm.1 r).measurable)).mono
      (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  have hi := g.equation
  have hf : Measurable f :=
    (rate_predictable a hi.predictable).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hs (r) := mix_fraction hq hq' (P := P.restrict B) (hme r)
    (ae_restrict_of_ae (hn.mono fun _ h => h r))
  have hj : Measurable (fun z : ℝ × Ω => ENNReal.ofReal (1 - exp (-(z.1*M t z.2)))) := by
    have h' := hme t
    fun_prop
  have hk : Measurable (fun c => fracWt q c * ∫⁻ ω in B,
      ENNReal.ofReal (1 - exp (-(c*M t ω))) ∂P) :=
    (show Measurable (fracWt q) by unfold fracWt; fun_prop).mul hj.lintegral_prod_right'
  rw [← hs t,← hs s,← frac_source a q hl hf,← lintegral_add_left hk]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  have hn' : ∀ᵐ ω ∂P.restrict B, 0 ≤ M s ω ∧ 0 ≤ M t ω :=
    ae_restrict_of_ae (hn.mono fun _ h => ⟨h s,h t⟩)
  have h := complement_mean (le_of_lt hc) (hme s) (hme t) hn'
    (gap_generator_of_input g (le_of_lt hc) hst hB)
  rw [h,mul_add]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (g.current r
    ((show (0:ℝ≥0) ≤ s from bot_le).trans_lt hr.1))] with ω hw
  rw [hw]
  rfl


theorem fraction_balance_of_input (g : GapInput D A ξ γ μ ν X Y u v)
    {s t : ℝ≥0} {B : Set Ω} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let W := fun r ω => ENNReal.ofReal (massDifference X Y ω r ^ q)
    (∫⁻ ω in B, W t ω ∂P) +
      (∫⁻ r in Ioc s t, ∫⁻ ω in B, W r ω * fracCost a q R (r,ω) ∂P ∂timeMeasure) ≤
        ∫⁻ ω in B, W s ω ∂P := by
  intro R W
  let M := fun r ω => massDifference X Y ω r
  let f := powerRate a (positiveGap A ξ γ u v)
  have hm : Martingale M F P := g.mart
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred (Z := M) (F := F) (fun r => (hm.1 r).measurable)).mono
      (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  have hi := g.equation
  have hf : Measurable f :=
    (rate_predictable a hi.predictable).mono (SheTheorem.predictable_le_ambient F) le_rfl
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hr : Measurable (powerRate a R) := (rate_predictable a
    (g.pred)).mono (SheTheorem.predictable_le_ambient F) le_rfl
  let U := fun z => ENNReal.ofReal (leftGap X Y z ^ q) * fracCost a q R z
  let V := fun z => fracPrice a q (leftGap X Y z) * ENNReal.ofReal (f z).toReal
  have hU : Measurable U :=
    (hl.pow_const q).ennreal_ofReal.mul (measurable_const.mul hr)
  have hV : Measurable V :=
    ((fracPrice_meas a q).comp hl).mul hf.ennreal_toReal.ennreal_ofReal
  have hswap {K : ℝ≥0 × Ω → ℝ≥0∞} (hk : Measurable K) :
      (∫⁻ r in Ioc s t, ∫⁻ ω in B, K (r,ω) ∂P ∂timeMeasure) =
      ∫⁻ ω in B, ∫⁻ r in Ioc s t, K (r,ω) ∂timeMeasure ∂P :=
    lintegral_lintegral_swap (f := fun r ω => K (r,ω)) hk.aemeasurable
  have hW : (∫⁻ r in Ioc s t, ∫⁻ ω in B, W r ω * fracCost a q R (r,ω) ∂P ∂timeMeasure) =
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, U (r,ω) ∂P ∂timeMeasure := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (g.current r
      ((show (0:ℝ≥0) ≤ s from bot_le).trans_lt h.1))] with ω hw
    unfold U
    rw [hw]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (fracNorm_pos hq hq')).ne'
    ENNReal.ofReal_ne_top).mp
  rw [hW, mul_add]
  refine le_trans ?_ (fraction_generator_of_input g hq hq' hst hB).symm.le
  refine add_le_add le_rfl ?_
  rw [hswap hU,hswap hV,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (hi.localCost t)] with ω hb
  have hfin : (∫⁻ r in Ioc s t, f (r,ω) ∂timeMeasure) < ∞ := by
    refine (lintegral_mono_set (Ioc_subset_Ioc_left (show 0 ≤ s from bot_le))).trans_lt ?_
    change amplitudeClock a (positiveGap A ξ γ u v) 0 t ω < ∞
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hb
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hf' : Measurable (fun r => f (r,ω)) := hf.comp measurable_prodMk_right
  filter_upwards [ae_lt_top hf' hfin.ne] with r h
  unfold U fracCost
  rw [mul_left_comm (ENNReal.ofReal (_ ^ q)) (ENNReal.ofReal (fracRate a q))]
  exact frac_rate_eq a hq hq' (r,ω) h


#print axioms gap_generator_of_input
#print axioms fraction_balance_of_input
end DotBias6
