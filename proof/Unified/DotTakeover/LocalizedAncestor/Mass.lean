import Unified.DotTakeover.LocalizedAncestor.Geometry
import Unified.Local16.Normalized
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Normalize the actual gap, with zero contribution at zero mass.
The Fubini step is valid for spatial atoms as well as densities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000

open Unified.Local16

def profile (Z : State) : Measure ℝ := (Z.toMeasure univ)⁻¹ • Z.toMeasure

theorem profile_total (Z : State) : profile Z univ ≤ 1 := ENNReal.inv_mul_le_one _

instance (Z : State) : IsFiniteMeasure (profile Z) :=
  ⟨(profile_total Z).trans_lt ENNReal.one_lt_top⟩

theorem profile_real (Z : State) (B : Set ℝ) :
    (profile Z).real B = Z.toMeasure.real B / Z.toMeasure.real univ := by
  change ((Z.toMeasure univ)⁻¹ * Z.toMeasure B).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

theorem profile_normalized {Ω : Type*} (X Y : Paths.Process Ω) (s : ℝ≥0)
    (ω : Ω) {B : Set ℝ} (hm : MeasurableSet B) :
    profile (gapState X Y s ω) B = normalized X Y s (B.indicator 1) ω := by
  unfold normalized
  dsimp only
  rw [lintegral_indicator_one hm]
  rfl

theorem profile_difference {Ω : Type*} (X Y : Paths.Process Ω) (s : ℝ≥0)
    (ω : Ω) (ho : (Y s ω).toMeasure ≤ (X s ω).toMeasure) (B : Set ℝ) :
    (profile (gapState X Y s ω)).real B =
      ((X s ω).toMeasure.real B - (Y s ω).toMeasure.real B) /
        ((X s ω).toMeasure.real univ - (Y s ω).toMeasure.real univ) := by
  have e : (X s ω).toMeasure = (gapState X Y s ω).toMeasure + (Y s ω).toMeasure :=
    (Measure.sub_add_cancel_of_le ho).symm
  rw [profile_real,e,measureReal_add_apply,measureReal_add_apply,
    add_sub_cancel_right,add_sub_cancel_right]

def read (Y Z : State) (r s B x : ℝ) : ℝ :=
  (window Y s B).indicator (fun a => (profile Z).real (Metric.ball a r)) x

theorem read_range (Y Z : State) (r s B x : ℝ) :
    0 ≤ read Y Z r s B x ∧ read Y Z r s B x ≤ 1 := by
  unfold read
  by_cases hw : x ∈ window Y s B
  · rw [indicator_of_mem hw]
    exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans
      ((ENNReal.toReal_mono ENNReal.one_ne_top (profile_total Z)).trans_eq ENNReal.toReal_one)⟩
  rw [indicator_of_notMem hw]
  exact ⟨le_rfl,zero_le_one⟩

theorem read_meas {S : Type*} [MeasurableSpace S] {Y Z : S → State} {x : S → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z) (hx : Measurable x) (r s B : ℝ) :
    Measurable (fun p => read (Y p) (Z p) r s B (x p)) := by
  let κ : Kernel S ℝ := ⟨fun p => profile (Z p),by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hZ.subtypeVal).inv.mul
      ((Measure.measurable_coe hA).comp hZ.subtypeVal)⟩
  let _ : IsFiniteKernel κ := ⟨1,ENNReal.one_lt_top,fun p => profile_total (Z p)⟩
  have hball : MeasurableSet {p : S × ℝ | dist p.2 (x p.1) < r} :=
    measurableSet_lt (measurable_snd.dist (hx.comp measurable_fst)) measurable_const
  have hb : Measurable (fun p => (profile (Z p)).real (Metric.ball (x p) r)) :=
    (Kernel.measurable_kernel_prodMk_left (κ:=κ) hball).ennreal_toReal
  have mh : Measurable (fun p => HeatStart.evolve (Y p) s (x p)) :=
    Absorption.joint_heat.comp (hY.prodMk (measurable_const.prodMk hx))
  convert hb.indicator (measurableSet_le mh (measurable_const (a:=B))) using 1
  funext p
  by_cases h : HeatStart.evolve (Y p) s (x p) ≤ B <;> simp [read,window,h]

theorem space_exchange (Y Z : State) (d r s B : ℝ) :
    Integrable (fun z => volume.real (fiber Y d r s B z)) (profile Z) ∧
    (∫ x in centers d, read Y Z r s B x) = ∫ z, volume.real (fiber Y d r s B z) ∂profile Z := by
  let f (x z : ℝ) := (window Y s B ∩ Metric.ball z r).indicator (1 : ℝ → ℝ) x
  have mf : Measurable (Function.uncurry f) := by
    have h : MeasurableSet {p : ℝ × ℝ | p.1 ∈ window Y s B ∧ dist p.1 p.2 < r} :=
      (measurable_fst (meas_window Y s B)).inter
        (measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const)
    exact (measurable_const (a:=(1:ℝ))).indicator h
  have hf : Integrable (Function.uncurry f) ((volume.restrict (centers d)).prod (profile Z)) := by
    unfold centers
    refine Integrable.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    by_cases h : p.1 ∈ window Y s B ∩ Metric.ball p.2 r <;>
      simp [Function.uncurry,f,h]
  have right (z : ℝ) : (∫ x in centers d, f x z) = volume.real (fiber Y d r s B z) := by
    unfold f fiber
    rw [setIntegral_indicator ((meas_window Y s B).inter measurableSet_ball)]
    exact setIntegral_const (1:ℝ) |>.trans (by simp)
  have left (x : ℝ) : read Y Z r s B x = ∫ z, f x z ∂profile Z := by
    by_cases hw : x ∈ window Y s B
    · rw [read,indicator_of_mem hw,← integral_indicator_one measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with z
      have h : x ∈ window Y s B ∩ Metric.ball z r ↔ z ∈ Metric.ball x r :=
        ⟨fun hz => Metric.mem_ball'.mpr (Metric.mem_ball.mp hz.2),
          fun hz => ⟨hw,Metric.mem_ball'.mpr (Metric.mem_ball.mp hz)⟩⟩
      by_cases hz : z ∈ Metric.ball x r <;> simp [f,h,hz]
    simp [read,f,Set.indicator,hw]
  constructor
  · simp_rw [← right]
    exact hf.integral_prod_right
  simp_rw [left,← right]
  exact integral_integral_swap (f:=f) hf

theorem state_move (Y Z : State) {h D T L u C k : ℝ}
    (hh : 0 < h) (hu : 0 < u) (he : h = D*u)
    (ht : 1 ≤ T) (hd : 2*T ≤ D) (hl : 0 < L)
    (hs : (L+1)*Real.sqrt h ≤ 1) :
    (∫ y in centers 1, read Y Z (L*Real.sqrt h) h (C*h^k) y) ≤
      spread D L * ∫ x in centers 2, read Y Z (Real.sqrt u) (T*u) (threshold D L C k * u^k) x := by
  obtain ⟨i₁,e₁⟩ := space_exchange Y Z 1 (L*Real.sqrt h) h (C*h^k)
  obtain ⟨i₂,e₂⟩ := space_exchange Y Z 2 (Real.sqrt u) (T*u) (threshold D L C k * u^k)
  rw [e₁,e₂,← integral_const_mul]
  exact integral_mono i₁ (i₂.const_mul _) (length_move Y hh hu he ht hd hl hs)

end Unified.DotTakeover.LocalizedAncestor
