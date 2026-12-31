import DotBias6.StopLaw
import Unified.Local16.RegBoundsActual
import Unified.Local16.Normalized

/-! Same W and same scheme c for the two solutions. This includes
Scheme.regularized with A = univ, for every strictly positive ξ. -/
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

theorem white_ratio
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    let Z := ratio X Y d
    Martingale Z F P ∧ (∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω) ∧
    (∀ᵐ ω ∂P, Z 0 ω = 1) ∧ (∀ᵐ ω ∂P, IsCadlag (fun r => Z r ω)) ∧
    (∀ᵐ ω ∂P, Continuous (fun r => Z r ω)) := by
  intro Z
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  refine ⟨?_,ratio_nonneg ho hd,?_,?_,?_⟩
  · have h : Z = d⁻¹ • (fun r ω => massDifference X Y ω r) := by
      funext r ω
      simp only [Z,ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rw [h]
    exact ((white_regularized_bounds hx le_rfl).1.heat.martingale.sub
      (white_regularized_bounds hy le_rfl).1.heat.martingale).smul _
  · filter_upwards [hx.data.initial,hy.data.initial] with ω h k
    simp only [Z,ratio,massDifference,h,k,he,div_self hd.ne']
  · filter_upwards [hx.data.cadlag,hy.data.cadlag] with ω h k
    exact ((h.continuous_comp hm).sub (k.continuous_comp hm)).continuous_comp
      (continuous_id.div_const d)
  · filter_upwards [hx.data.gaussian rfl,hy.data.gaussian rfl] with ω h k
    exact ((hm.comp h).sub (hm.comp k)).div_const d

theorem white_gap_heat
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hst : s < T) {B : Set Ω} (hB : MeasurableSet[F s] B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in B, ∫⁻ y, f y ∂(gapState X Y T ω : Measure ℝ) ∂P) =
      ∫⁻ ω in B, ∫⁻ y, heatBorel ((T:ℝ)-s) f y ∂(gapState X Y s ω : Measure ℝ) ∂P := by
  have bxx := (white_regularized_bounds hx le_rfl).1.heat
  have byy := (white_regularized_bounds hy le_rfl).1.heat
  let L := P.restrict B
  let G := gapState X Y
  have mx (r) : Measurable (X r) := (hx.data.adapted r).mono (F.le r) le_rfl
  have my (r) : Measurable (Y r) := (hy.data.adapted r).mono (F.le r) le_rfl
  have mw (r) : Measurable (G r) :=
    (gap_adapted hx.data.adapted hy.data.adapted ho r).mono (F.le r) le_rfl
  have eq (r) : meanMeasure L (X r) = meanMeasure L (G r) + meanMeasure L (Y r) :=
    mean_add_gap (mx r) (my r) (mw r)
      (ae_restrict_of_ae (ho.mono fun _ h => (Measure.sub_add_cancel_of_le (h r)).symm))
  have fy (r) : IsFiniteMeasure (meanMeasure L (Y r)) :=
    mean_finite (my r) ((byy.martingale).integrable r).integrableOn
  have fx : IsFiniteMeasure (meanMeasure L (X s)) :=
    mean_finite (mx s) ((bxx.martingale).integrable s).integrableOn
  have : IsFiniteMeasure (meanMeasure L (G s)) := isFiniteMeasure_of_le (meanMeasure L (X s)) (by
    rw [eq s]
    exact Measure.le_add_right le_rfl)
  have hfs := fy s
  have hfT := fy T
  have he := bxx.conditional hst hB
  have he' : meanMeasure L (Y T) = diffuse ((T:ℝ)-s) (meanMeasure L (Y s)) :=
    byy.conditional hst hB
  rw [eq T,eq s,diffuse_add,← he'] at he
  have hk := congrArg (fun ρ => ρ - meanMeasure L (Y T)) he
  simp only [Measure.add_sub_cancel] at hk
  rw [← mean_lintegral (mw T) hf,hk,diffuse_lintegral _ _ hf]
  exact mean_lintegral (mw s) (heatBorel_meas _ hf)

theorem white_mass_bias
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Q := Bias.law P (ratio X Y d) T
    IsProbabilityMeasure Q ∧
    (∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
        b ≤ Function.leftLim (massDifference X Y ω) t) ∧
    ∀ s ≤ T, ∀ B : Set Ω, MeasurableSet[F s] B → ∀ r : ℝ, 0 ≤ r →
      Q (B ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
        ENNReal.ofReal r * Q B := by
  intro Q
  obtain ⟨hm,hn,h0,hc,hc'⟩ := white_ratio hx hy ho hd he
  refine ⟨Bias.probability hm hn h0 T,?_,?_⟩
  · have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [Bias.positive hm hn hc h0 T,(hx.data.cadlag.and hy.data.cadlag).filter_mono hac.ae_le] with ω hw h
    obtain ⟨b,hb,hb'⟩ := hw
    have hk : IsCadlag (massDifference X Y ω) := by
      have f := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
      exact (h.1.continuous_comp f).sub (h.2.continuous_comp f)
    have hl (t) (ht : t ≤ T) := (le_div_iff₀ hd).mp (hb' t ht).1
    refine ⟨b*d,mul_pos hb hd,fun t ht => ⟨hl t ht,?_⟩⟩
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with rfl | ht'
    · rw [leftLim_eq_of_isBot (show IsBot (0:ℝ≥0) from isBot_bot)]
      exact hl _ ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht'⟩
    exact ge_of_tendsto (hk.tendsto_nhdsLT_leftLim t)
      (mem_of_superset (self_mem_nhdsWithin (s := Iio t)) fun u h => hl u ((show u < t from h).le.trans ht))
  · intro s hs B hB r hr
    refine le_trans ?_ (Bias.passage hm hn (hc.mono fun _ h => h.isRightContinuous) hs hB hr)
    apply measure_mono
    rintro ω ⟨hb,t,ht,h⟩
    refine ⟨hb,t,ht,?_⟩
    rw [ratio,ratio,← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hd).mpr h

theorem white_normalized_heat
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s < t) (ht : t ≤ T) {B : Set Ω} (hB : MeasurableSet[F s] B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    let Q := Bias.law P (ratio X Y d) T
    (∫⁻ ω in B, normalized X Y t f ω ∂Q) =
      ∫⁻ ω in B, normalized X Y s (heatBorel ((t:ℝ)-s) f) ω ∂Q := by
  intro Q
  have hm := (white_ratio hx hy ho hd he).1
  unfold Q
  rw [project_normalized hx.data.adapted hy.data.adapted ho hd hm ht (F.mono hst.le _ hB) hf,
    project_normalized hx.data.adapted hy.data.adapted ho hd hm (hst.le.trans ht) hB
      (heatBorel_meas _ hf),white_gap_heat hx hy ho hst hB hf]

#check @white_mass_bias
#check @white_normalized_heat
#print axioms white_ratio
#print axioms white_mass_bias
#print axioms white_normalized_heat
end DotBias6
