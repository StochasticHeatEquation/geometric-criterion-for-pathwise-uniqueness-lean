import Unified.Local16.Damped

/-! A conditional bound for the compensated logarithm under mass bias. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {s t T : ℝ≥0} {B : Set Ω}
  {M : ℝ≥0 → Ω → ℝ} {d q : ℝ} {a : Index} {R : Ω → ℝ≥0 → ℝ → ℝ}

theorem damped_transfer (hq : 0 < q) (hq' : q < 1)
    (hd : 0 < d) (hm : Adapted F M) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω)
    (hz : Martingale (fun t ω => M t ω / d) F P)
    (hp : MarkedPredictable F (driver R))
    (hdis : Dissipates F P (powerMass M q) (fracCost a q R))
    (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B)
    (hgood : ∀ᵐ ω ∂Bias.law P (fun r ω => M r ω / d) T,
      0 < M s ω ∧ 0 < M t ω ∧ amplitudeClock a R 0 t ω < ∞) :
    let Z := fun r ω => M r ω / d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    (∫⁻ ω in B, ENNReal.ofReal (exp (-damped a (1-q) (L t ω - L s ω)
      (K t ω - K s ω))) ∂Q) ≤ Q B := by
  intro Z Q L K
  let E := {ω | 0 < M s ω ∧ 0 < M t ω ∧ amplitudeClock a R 0 t ω < ∞}
  let G := fun ω => ENNReal.ofReal (exp (-damped a (1-q) (L t ω - L s ω) (K t ω - K s ω)))
  have hk := clock_adapted hp a
  have hs : Measurable[F t] (M s) := (hm s).mono (F.mono hst) le_rfl
  have h₁ : Measurable[F t] (K s) := ((hk s).mono (F.mono hst) le_rfl).ennreal_toReal
  have h₂ : Measurable[F t] (K t) := (hk t).ennreal_toReal
  have he : MeasurableSet[F t] E :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) hs).inter
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) (hm t)).inter
        (measurableSet_lt (hk t) (measurable_const (a := (∞:ℝ≥0∞)))))
  have hl₁ : Measurable[F t] (L s) := (hs.div_const d).log.sub (measurable_const.mul h₁)
  have hl₂ : Measurable[F t] (L t) := ((hm t).div_const d).log.sub (measurable_const.mul h₂)
  have hg : Measurable[F t] G :=
    ((measurable_const.mul (hl₂.sub hl₁)).add (measurable_const.mul (h₂.sub h₁))).neg.exp.ennreal_ofReal
  have hf : Measurable[F.predictable] (fracCost a q R) :=
    measurable_const.mul (rate_predictable a hp)
  have hzn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω :=
    hn.mono fun _ h r => div_nonneg (h r) hd.le
  have heq : G =ᵐ[Q.restrict B] E.indicator G :=
    ae_restrict_of_ae (hgood.mono fun ω h => (indicator_of_mem (show ω ∈ E from h) G).symm)
  rw [lintegral_congr_ae heq,set_project hz hzn ht (F.mono hst _ hb) (hg.indicator he),
    bias_mass_event hd hz hn (hst.trans ht) hb]
  refine le_trans ?_ (ENNReal.div_le_div_right (mass_back hq hm hn hf hdis hst hb) _)
  rw [div_eq_mul_inv _ (ENNReal.ofReal d),← lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne')]
  refine lintegral_mono fun ω => ?_
  by_cases hw : ω ∈ E
  · rw [indicator_of_mem hw,ENNReal.ofReal_div_of_pos hd,div_eq_mul_inv,mul_right_comm]
    exact mul_le_mul_left (damped_path hq hq' (hf.mono (SheTheorem.predictable_le_ambient F) le_rfl)
      hst hw.2.2 hw.1 hw.2.1 hd) _
  · rw [indicator_of_notMem hw,mul_zero]
    exact zero_le

end Unified.Local16
