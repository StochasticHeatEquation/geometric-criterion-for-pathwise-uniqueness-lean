import DotBias6.PinAt
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}


theorem white_ratio_through
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    let Z := pinAt (ratio X Y d) T
    Martingale Z F P ∧ (∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω) ∧
    (∀ᵐ ω ∂P, Z 0 ω = 1) ∧ (∀ᵐ ω ∂P, IsCadlag (fun r => Z r ω)) ∧
    (∀ᵐ ω ∂P, Continuous (fun r => Z r ω)) := by
  intro Z
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  have hc : ∀ᵐ ω ∂P, Continuous (fun r => Z r ω) := by
    filter_upwards [hx.data.gaussian rfl,hy.data.gaussian rfl] with ω h k
    exact (((hm.comp h).sub (hm.comp k)).div_const d).comp (continuous_id.min continuous_const)
  refine ⟨pinAt_martingale ?_ T,pinAt_nonneg ho hd,?_,hc.mono fun _ h => h.isCadlag,hc⟩
  · have h : ratio X Y d = d⁻¹ • (fun r ω => massDifference X Y ω r) := by
      funext r ω
      simp only [ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rw [h]
    exact ((white_regularized_bounds hx le_rfl).1.heat.martingale.sub
      (white_regularized_bounds hy le_rfl).1.heat.martingale).smul _
  · filter_upwards [hx.data.initial,hy.data.initial] with ω h k
    simp only [Z,pinAt,min_eq_left (show (0:ℝ≥0) ≤ T from bot_le),ratio,massDifference,h,k,he,div_self hd.ne']

theorem white_localization_through
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)  :
    let Z := pinAt (ratio X Y d) T
    let Q := Bias.law P Z T
    let τ := whiteCut Z T
    (∀ k : ℝ, 1 < k →
      IsStoppingTime F (τ k) ∧ (∀ ω, τ k ω ≤ (T : WithTop ℝ≥0)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ (τ k ω).untopA, 1/k ≤ Z t ω ∧ Z t ω ≤ k) ∧
      ∀ σ, ∀ hs : IsStoppingTime F σ, σ ≤ τ k →
        IsProbabilityMeasure (stopLaw P Z σ) ∧
        (∀ B, MeasurableSet[hs.measurableSpace] B → Q B = stopLaw P Z σ B) ∧
        ∀ B, MeasurableSet B →
          ENNReal.ofReal (1/k) * P B ≤ stopLaw P Z σ B ∧
          stopLaw P Z σ B ≤ ENNReal.ofReal k * P B) ∧
    (∀ᵐ ω ∂Q, ∀ᶠ k : ℝ in atTop, τ k ω = (T : WithTop ℝ≥0)) := by
  intro Z Q τ
  obtain ⟨hm,hn,h0,hc,hc'⟩ := white_ratio_through hx hy ho hd he
  have hcbar {ω} (hw : Continuous (fun t => Z t ω)) (k : ℝ) :
      Continuous (fun t => barrier Z k t ω) :=
    (hw.sub continuous_const).max (continuous_const.sub hw)
  constructor
  · intro k hk
    let V := barrier Z k
    have hstop : IsStoppingTime F (τ k) := first_stop (a := 0) (P := P)
      (V := V) (fun t _ => (((hm.1 t).measurable.sub measurable_const).max
        (measurable_const.sub (hm.1 t).measurable)))
      (hc'.mono fun _ hw t => (hcbar hw k).continuousWithinAt) T 0
    have hle (ω) : τ k ω ≤ (T : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (Function.hittingBtwn_le ..)
    have bound : ∀ᵐ ω ∂P, ∀ t ≤ (τ k ω).untopA, 1/k ≤ Z t ω ∧ Z t ω ≤ k := by
      filter_upwards [hc',h0] with ω hw hzero t ht
      change t ≤ crossAt V 0 T 0 ω at ht
      have hpre (u) (hu : u < t) : V u ω ≤ 0 :=
        not_lt.mp (Function.notMem_of_lt_hittingBtwn (f := fun r => V r ω)
          (t₀ := 0) (t₁ := T) (A := Ioi 0) bot_le (hu.trans_le ht))
      rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with e|e
      · rw [← e]
        change 1/k ≤ pinAt (ratio X Y d) T 0 ω ∧ pinAt (ratio X Y d) T 0 ω ≤ k
        rw [hzero]
        exact ⟨(div_le_iff₀ (zero_lt_one.trans hk)).mpr (by simpa using hk.le),hk.le⟩
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,e⟩
      have hv : V t ω ≤ 0 := le_of_tendsto
        (show ContinuousWithinAt (fun u => V u ω) (Iio t) t from (hcbar hw k).continuousWithinAt).tendsto
        (mem_of_superset (self_mem_nhdsWithin (s := Iio t)) hpre)
      exact ⟨sub_nonpos.mp (max_le_iff.mp hv).2,sub_nonpos.mp (max_le_iff.mp hv).1⟩
    refine ⟨hstop,hle,bound,?_⟩
    intro σ hs hσ
    have ht (ω) := (hσ ω).trans (hle ω)
    refine ⟨stop_probability hm hn hc h0 hs ht,fun _ hB => stop_agree hm hn hc hs ht hB,?_⟩
    intro B hB
    have hval : ∀ᵐ ω ∂P.restrict B,
        1/k ≤ stoppedValue Z σ ω ∧ stoppedValue Z σ ω ≤ k :=
      ae_restrict_of_ae (bound.mono fun ω hw => hw _ (WithTop.untopA_mono
        ((hle ω).trans_lt (WithTop.coe_lt_top T)).ne (hσ ω)))
    rw [stopLaw,withDensity_apply _ hB,← setLIntegral_const,← setLIntegral_const]
    exact ⟨lintegral_mono_ae (hval.mono fun _ h => ENNReal.ofReal_le_ofReal h.1),
      lintegral_mono_ae (hval.mono fun _ h => ENNReal.ofReal_le_ofReal h.2)⟩
  · have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hc'.filter_mono hac.ae_le,Bias.positive hm hn hc h0 T] with ω hw hp
    obtain ⟨b,hb,hb'⟩ := hp
    obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (show (0:ℝ≥0) ≤ T from bot_le)) hw.continuousOn
    filter_upwards [eventually_gt_atTop (max (Z s ω) (1/b))] with k hk
    obtain ⟨hu,hl⟩ := max_lt_iff.mp hk
    have hk' : 0 < k := (one_div_pos.mpr hb).trans hl
    let t := crossAt (barrier Z k) 0 T 0 ω
    have ht : t ≤ T := Function.hittingBtwn_le ..
    suffices t = T by exact congrArg (fun r : ℝ≥0 => (r : WithTop ℝ≥0)) this
    by_contra h
    have he' : 0 ≤ barrier Z k t ω :=
      first_val (V := barrier Z k) (fun _ => (hcbar hw k).continuousWithinAt) (lt_of_le_of_ne ht h)
    have hlow : 1/k < b := (div_lt_iff₀ hk').mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hb).mp hl)
    exact he'.not_gt (max_lt (sub_neg.mpr ((hs (show t ∈ Icc 0 T from ⟨bot_le,ht⟩)).trans_lt hu))
      (sub_neg.mpr (hlow.trans_le (hb' t ht).1)))

#print axioms white_ratio_through
#print axioms white_localization_through
end DotBias6
