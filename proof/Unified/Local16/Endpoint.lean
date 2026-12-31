import Unified.Local16.StoppedMass
import Unified.Local16.Order
import Unified.TailProjected
import Mathlib.Analysis.MeanInequalitiesPow

/-! Endpoint γ = 1/α. The first mass moment alone controls the clock,
so no separate root-moment assumption is needed at this endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem shifted_power_le (a : Index) (A : Set ℝ) (hξ : 0 ≤ ξ)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (y : ℝ) (r : ℝ≥0) :
    ‖shifted A ξ γ y r‖ₑ ^ a.val ≤ (r : ℝ≥0∞) ^ (γ * a.val) := by
  have ha := (zero_lt_one.trans a.property.1).le
  have h : |shifted A ξ γ y r| ≤ (r : ℝ) ^ γ := by
    by_cases hy : y ∈ A
    · rw [shifted,indicator_of_mem hy,max_eq_right (NNReal.coe_nonneg r),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hξ
          (le_add_of_nonneg_left (NNReal.coe_nonneg r)) hγ))]
      exact sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow (NNReal.coe_nonneg r) hξ hγ hg)
    · rw [shifted,indicator_of_notMem hy,abs_zero]
      exact Real.rpow_nonneg (NNReal.coe_nonneg r) _
  rw [Real.eNorm_eq_ofReal_abs,ENNReal.rpow_mul]
  refine ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal h).trans_eq ?_) ha
  rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg r) hγ]
  simp

variable [F.IsComplete P] [F.IsRightContinuous]

theorem field_first (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (T : ℝ≥0) :
    (∫⁻ ω, ∫⁻ s in Ioc (0:ℝ) T, ∫⁻ y, (u s.toNNReal ω y : ℝ≥0∞) ∂volume ∂volume ∂P) ≤
      (μ.mass : ℝ≥0∞) * ENNReal.ofReal T := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hx.paths.predictable
      (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hu : Measurable (fun p : (Ω × ℝ) × ℝ => (u p.1.2.toNNReal p.1.1 p.2 : ℝ≥0∞)) :=
    (hm.comp (((measurable_real_toNNReal.comp measurable_fst.snd).prodMk
      measurable_fst.fst).prodMk measurable_snd)).coe_nnreal_ennreal
  rw [lintegral_lintegral_swap hu.lintegral_prod_right'.aemeasurable]
  have hL := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hx.paths.leftDensity)
  have he : (∫⁻ _s in Ioc (0:ℝ) T, (μ.mass : ℝ≥0∞)) =
      (μ.mass : ℝ≥0∞) * ENNReal.ofReal T := by rw [setLIntegral_const,Real.volume_Ioc,sub_zero]
  refine le_trans (lintegral_mono_ae ?_) he.le
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (show Ioc (0:ℝ) (T:ℝ) ⊆ Ioi 0 from Ioc_subset_Ioi_self) hL] with s hs hw
  have ht := Real.toNNReal_pos.mpr hs.1
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a s.toNNReal)
  refine le_trans (lintegral_mono_ae ?_) (mass_first hA hx s.toNNReal)
  filter_upwards [hw,mass_jumps hx,hz] with ω hd hj h
  have heq := sub_eq_zero.mp (hj.2 _ ht (fun p hp =>
    measure_mono_null (singleton_subset_iff.mpr hp) h))
  have heq' := NNReal.coe_injective heq
  change (∫⁻ y, (u s.toNNReal ω y : ℝ≥0∞)) ≤ ((X s.toNNReal ω).mass : ℝ≥0∞)
  rw [heq',FiniteMeasure.ennreal_mass]
  change FiniteMeasure.toMeasure (Function.leftLim (fun r => X r ω) s.toNNReal) =
    Paths.densityMeasure (u s.toNNReal ω) at hd
  rw [hd,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

theorem endpoint_clock (hA : Bornology.IsBounded A) (hξ : 0 ≤ ξ)
    (hx : JumpEquation D (shifted A ξ (1/a.val)) μ X u) (T : ℝ≥0) :
    (∫⁻ ω, amplitudeClock a (fun w s y => shifted A ξ (1/a.val) y (u s w y))
      0 T ω ∂P) ≤ (μ.mass : ℝ≥0∞) * ENNReal.ofReal T := by
  have ha := zero_lt_one.trans a.property.1
  refine le_trans (lintegral_mono ?_) (field_first hA hx T)
  intro ω
  dsimp only
  rw [amplitudeClock_eq (H := fun s w y => shifted A ξ (1/a.val) y (u s w y)),Tail.clock,
    NNReal.coe_zero]
  refine lintegral_mono fun s => lintegral_mono fun y => ?_
  simpa only [one_div,inv_mul_cancel₀ ha.ne',ENNReal.rpow_one] using
    shifted_power_le a A hξ (one_div_pos.mpr ha).le
      ((div_le_one ha).mpr a.property.1.le) y (u s.toNNReal ω y)

theorem endpoint_root (hA : Bornology.IsBounded A) (hξ : 0 ≤ ξ)
    (hx : JumpEquation D (shifted A ξ (1/a.val)) μ X u) :
    RootBound a P A ξ (1/a.val) u := by
  intro T
  have ha := zero_lt_one.trans a.property.1
  let B := amplitudeClock a (fun w s y => shifted A ξ (1/a.val) y (u s w y)) 0 T
  have hb : (∫⁻ ω, B ω ∂P) < ∞ :=
    (endpoint_clock hA hξ hx T).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have h (ω : Ω) : B ω ^ (1/a.val) ≤ 1 + B ω := by
    rcases le_total (B ω) 1 with h|h
    · exact (ENNReal.rpow_le_one h (one_div_pos.mpr ha).le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h ((div_le_one ha).mpr a.property.1.le)).trans
        (by rw [ENNReal.rpow_one]; exact le_add_self)
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hb⟩

end Unified.Local16
