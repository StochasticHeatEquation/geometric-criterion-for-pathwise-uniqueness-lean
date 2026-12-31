import Actual.Predictable
import Actual.Chain

open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {γ a : ℝ} {K : ℝ≥0∞} {T : ℝ≥0}

def terminal (T : ℝ≥0) (x : ℝ) := onTime T (MildKernel.φ T x)

theorem terminal_meas (T : ℝ≥0) (x : ℝ) : Measurable (terminal T x) := by
  have hm : Measurable (fun z : ℝ≥0 × ℝ => heatKernel ((T:ℝ)-z.1) (x-z.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub
      (NNReal.continuous_coe.measurable.comp measurable_fst))) ?_ measurable_const
    fun_prop
  have he : terminal T x = (Prod.fst ⁻¹' Ioc 0 T).indicator
      (fun z : ℝ≥0 × ℝ => heatKernel ((T:ℝ)-z.1) (x-z.2)) := by
    ext z
    by_cases h : z.1 ∈ Ioc 0 T <;> simp [terminal,onTime,MildKernel.φ,h]
  rw [he]
  exact hm.indicator (measurable_fst measurableSet_Ioc)

omit m in
theorem terminal_energy (ha : 1 < a) (hg : 0 < γ) (hg' : γ < 1)
    (ht : 0 < T) (x : ℝ) (ω : Ω) (hu : Measurable (field u ω)) :
    Tail.clock a 0 T (probe u γ T x T) ω =
      ENNReal.ofReal ((T:ℝ)^scaling a γ)^a * scaleClock a γ T x (field u ω) := by
  have ha0 := zero_lt_one.trans ha
  rw [probe_energy,scaleClock,← scale_clock (r:=(T:ℝ)) ha hg hg' ht x hu]
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel ((T:ℝ)-p.1) (x-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_fst))
      ?_ measurable_const
    fun_prop
  have hf : Measurable (raw a (a*γ) T x (field u ω)) :=
    (hm.ennreal_ofReal.pow_const a).mul (hu.coe_nnreal_ennreal.pow_const _)
  rw [boxMeasure,lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro y
  unfold heatInput raw
  rw [Real.eNorm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (by positivity)),
    ENNReal.ofReal_mul (heatKernel_nonneg _ _),ENNReal.mul_rpow_of_nonneg _ _ ha0.le,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg.le, ENNReal.ofReal_coe_nnreal,
    ← ENNReal.rpow_mul,mul_comm γ]

theorem terminal_clock (path : Paths.WeakData P F a μ X u)
    (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hk : K ≠ ⊤) (hi : LMass P (field u) (a*γ)) (strips : Strips P u μ a γ 1 K)
    (ht : 0 < T) (x : ℝ) :
    (∫⁻ ω, Tail.clock a 0 T (probe u γ T x T) ω ∂P) ≠ ∞ := by
  have ha0 := zero_lt_one.trans ha
  have hg0 : 0 < γ := lt_of_lt_of_le (by positivity) hg
  have hu := field_measurable F path.predictable
  have hm : ScaledMild P (field u) μ a γ 1 K := fun r hr y =>
    local_of_strips (by positivity) (scaled_measurable _ _ hu) (strips r hr y)
  have h := scaled_moment ha ha' hg hg' le_rfl hk hu hi hm ht x
  simp only [ENNReal.rpow_one] at h
  have he := ENNReal.rpow_ne_top_of_nonneg ha0.le
    (ENNReal.ofReal_ne_top (r:=((T:ℝ)^scaling a γ)))
  simp_rw [fun ω => terminal_energy ha hg0 hg' ht x ω
    (hu.comp ((measurable_const (a:=ω)).prodMk measurable_id))]
  rw [lintegral_const_mul' _ _ he]
  exact ENNReal.mul_ne_top he (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (boundC_finite _ _ _ _) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top⟩)) h)

variable {M : ℝ≥0 → Ω → ℝ}

theorem peak_finite (ha : 1 < a) (hm : Adapted F M) (hc : ∀ ω, IsCadlag (fun s => M s ω))
    {H : ℝ≥0 → Ω → ℝ → ℝ} (hp : Tail.Pred F H)
    (he : (∫⁻ ω, Tail.clock a 0 T H ω ∂P) ≠ ∞)
    (hw : WindowInputs P {G | MeasurableSet[F 0] G}
      (Tail.maximum 0 T M) (Tail.clock a 0 T H) a 1 K) (hk : K ≠ ∞) :
    (∫⁻ ω, Tail.maximum 0 T M ω ∂P) ≠ ∞ := by
  have hme := hp.clock a 0 T
  have ht := ae_lt_top hme he
  have h := (noise_clock_window (α:=a) (q:=1) P (F 0) (F.le _) (NNReal.coe_nonneg 0) (NNReal.coe_le_coe.mpr (show (0:ℝ≥0) ≤ T from bot_le)) (fun s => H s.toNNReal) (fun s => M s.toNNReal) ht
    (Tail.maximum_meas hm hc 0 T) hme hw).2.1
  simp only [ENNReal.rpow_one] at h
  have ha0 := zero_lt_one.trans ha
  have hpw : 0 < 1/a := by positivity
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hk
    (ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hpw.le he)
      (prob_power hpw ((div_le_one ha0).mpr ha.le) hme))) h

end SHEClosed.Actual
