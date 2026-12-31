import Actual.JumpSum
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Stable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}

variable {ι : Stable.Index} {w : ℝ → ℝ} {C d : ℝ≥0∞} {T : ℝ≥0}

def ScaleBound (ι : Stable.Index) (w : ℝ → ℝ) (a : ℝ) (C : ℝ≥0∞) :=
  ∀ x : ℝ, (∫⁻ z, cost (x * w z) ∂marks ι) ≤ C * ‖x‖ₑ^a

omit mΩ in
theorem lift_spent (hm : Measurable w) (hC : C ≠ ∞) (hw : ScaleBound ι w a C)
    {f u : Ω → Plane → ℝ} (ω : Ω) (hf : Measurable (f ω)) (hu : Measurable (u ω))
    (ha : 0 < a) (T : ℝ≥0) :
    spent ι (lift w f - lift w u) ω T ≤ C * gap a T (f ω) (u ω)^a := by
  have ht : {p : Point | p.1 ≤ T} =ᵐ[intensity ι] Ioc 0 T ×ˢ univ := by
    filter_upwards [no_fixed_time ι 0] with p hp
    have hpos : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [hpos]
  let H := fun z : Plane => f ω z - u ω z
  have h : Measurable H := hf.sub hu
  have hh : Measurable (fun p : Point => cost (H (p.1,p.2.1)*w p.2.2)) :=
    cost_cont.measurable.comp ((h.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul (hm.comp (measurable_snd.comp measurable_snd)))
  rw [gap_eq ha hf hu,one_div,ENNReal.rpow_inv_rpow ha.ne',Clock.spaceTime,
    lintegral_prod _ (h.eNorm.pow_const a).aemeasurable,Clock.time_comap]
  simp only [spent,Pi.sub_apply,lift,← sub_mul]
  erw [Measure.restrict_congr_set ht,intensity,← Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod _ hh.aemeasurable,← lintegral_const_mul' _ _ hC]
  apply lintegral_mono
  intro s
  dsimp only
  erw [lintegral_prod _ (hh.comp (measurable_prodMk_left (x:=s))).aemeasurable,
    ← lintegral_const_mul' _ _ hC]
  exact lintegral_mono fun y => hw (H (s,y))

theorem jump_risk [IsProbabilityMeasure P] (hm : Measurable w) (hC : C ≠ ∞)
    (hw : ScaleBound ι w a C) {f u : Ω → Plane → ℝ} (hf : ∀ ω, Measurable (f ω))
    (hu : ∀ ω, Measurable (u ω)) (ha : 0 < a)
    (h : P {ω | d ≤ gap a T (f ω) (u ω)} ≤ d) :
    risk ι P (lift w f - lift w u) T ≤ C * d^a + d := by
  classical
  let A := {ω | d ≤ gap a T (f ω) (u ω)}
  have hl : (∫⁻ ω, C * d^a + A.indicator (fun _ => 1) ω ∂P) ≤ C * d^a + d := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact add_le_add le_rfl ((lintegral_indicator_const_le A 1).trans (by rwa [one_mul]))
  apply le_trans _ hl
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω]
    exact (min_le_left ..).trans (le_add_of_nonneg_left zero_le)
  · rw [indicator_of_notMem hω,add_zero]
    exact (min_le_right ..).trans ((lift_spent hm hC hw ω (hf ω) (hu ω) ha T).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (le_of_not_ge hω) ha.le)))

def modulus (ε : ℝ) (b : ℝ≥0∞) :=
  b + (b / ENNReal.ofReal (ε/2/2)^2 + (2*b) / ENNReal.ofReal (ε/2/2))

theorem modulus_small (ha : 0 < a) (hC : C ≠ ∞)
    {ε : ℝ} (he : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ d : ℝ≥0∞, 0 < d ∧ modulus ε (C * d^a + d) ≤ η := by
  have hd : Tendsto (fun d : ℝ≥0∞ => d^a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos ha] using
      (ENNReal.continuous_rpow_const (y:=a)).continuousWithinAt (x:=(0:ℝ≥0∞)) (s:=Ioi 0) |>.tendsto
  have hb := (ENNReal.Tendsto.const_mul hd (Or.inr hC)).add (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero,zero_add] at hb
  have hp := (ENNReal.ofReal_pos.mpr (half_pos (half_pos he))).ne'
  have hx := hb.add ((ENNReal.Tendsto.div_const hb (Or.inr (pow_ne_zero 2 hp))).add
    (ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul hb
      (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞))) (Or.inr hp)))
  simp only [ENNReal.zero_div,mul_zero,add_zero] at hx
  obtain ⟨d,hd,he'⟩ := (Eventually.and (self_mem_nhdsWithin (a:=(0:ℝ≥0∞)) (s:=Ioi 0))
    (ENNReal.tendsto_nhds_zero.mp hx η hη)).exists
  exact ⟨d,hd,he'⟩

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM ι P F} {I : ℝ≥0 → Ω → ℝ} {idx : Record} {A : Ω → ArrayR}

theorem jump_accurate (hm : Measurable w) (hC : C ≠ ∞) (hw : ScaleBound ι w a C)
    (hA : JumpArray D w idx A) (b : Scheme a) (h : Admissible a γ)
    (hg : Good g) (hv : Paths.PredictableField F.predictable v)
    {f : Ω → Plane → ℝ} (hf : ∀ ω, Measurable (f ω)) (hi : Compensated D (lift w f) I)
    {Y : Ω → ℝ} (hy : Y =ᵐ[P] I N) {ε : ℝ} (he : 0 < ε) {η : ℝ≥0∞}
    (hd : modulus ε (C * d^a + d) ≤ η) :
    Accurate P idx b γ g (slices v) N id A Y f ε η d := by
  intro K m hk
  obtain ⟨J,hj,hj'⟩ := comp_proxy hA b h hg hv N K m
  have hr := jump_risk hm hC hw hf (u:=stencil b γ g (slices v) N K m)
    (fun ω => simple_meas ..) (zero_lt_one.trans h.lower) hk
  have hs := (hi.sub hj).isIntegral.risk_bound (hi.sub hj).predictable N he
  refine (measure_mono_ae ?_).trans (hs.trans (le_trans ?_ hd))
  · filter_upwards [hy,hj'] with ω hw hy'
    intro he'
    exact ⟨N,le_rfl,by simpa only [Pi.sub_apply,← hw,hy',id_eq] using he'⟩
  · exact add_le_add hr (add_le_add (ENNReal.div_le_div_right hr _)
      (ENNReal.div_le_div_right (mul_le_mul' le_rfl hr) _))
end SHEClosed.Actual.Limit
