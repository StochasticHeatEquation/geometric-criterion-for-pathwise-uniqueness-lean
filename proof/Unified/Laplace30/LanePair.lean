import Unified.Laplace30.DynamicGrid
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

abbrev Plane (Ω : Type*) := ℝ × Ω × ℝ

def lane (f : Plane Ω → ℝ) (p : ℝ × Ω) (x : ℝ) := f (p.1,p.2,x)
def sqLane (f : Plane Ω → ℝ) (p : ℝ × Ω) := ∫ x, (lane f p x)^2

omit [IsProbabilityMeasure P] in
theorem lane_mem [SFinite P] {f : Plane Ω → ℝ} (h : MemLp f 2 (planeNoise P)) :
    ∀ᵐ p ∂volume.prod P, MemLp (lane f p) 2 := by
  have q := measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)
  have hi := q.integrable_comp_of_integrable h.integrable_sq
  have hm := h.aestronglyMeasurable.comp_measurePreserving q
  filter_upwards [hi.prod_right_ae,hm.prodMk_left] with p hp hmp
  exact (memLp_two_iff_integrable_sq hmp).mpr hp

omit [IsProbabilityMeasure P] in
theorem lane_converges [SFinite P] {f : ℕ → Plane Ω → ℝ}
    (h : ∀ n, MemLp (f n) 2 (planeNoise P))
    (ht : Tendsto (fun n => ∫ z, (f n z)^2 ∂planeNoise P) atTop (𝓝 0)) :
    TendstoInMeasure (volume.prod P) (fun n => sqLane (f n)) atTop 0 := by
  have q := measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)
  refine tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero ?_
  have hl := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hi := q.integrable_comp_of_integrable (h n).integrable_sq
  have hf : Integrable (sqLane (f n)) (volume.prod P) := hi.integral_prod_left
  have hp (z : ℝ × Ω) : 0 ≤ sqLane (f n) z := integral_nonneg fun _ => sq_nonneg _
  dsimp only
  rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← q.integral_comp' (fun z => (f n z)^2),integral_prod (fun x => (f n (MeasurableEquiv.prodAssoc x))^2) hi]
  change ENNReal.ofReal (∫ p, sqLane (f n) p ∂volume.prod P) = _
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hp)]
  exact lintegral_congr_ae (ae_of_all _ fun p => by
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hp p)])

theorem lane_pair_bound {f : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ‖∫ x, f x * g x‖ ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume) Real.HolderConjugate.two_two
    (f:=fun x => ‖f x‖) (g:=fun x => ‖g x‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,←Real.sqrt_eq_rpow] at h
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_mul,Real.norm_eq_abs] using h

theorem lane_pair_limit {f : ℕ → ℝ → ℝ} {y : ℝ → ℝ} (hg : HasCompactSupport g)
    (h : ∀ n, MemLp (f n) 2) (i : MemLp y 2)
    (he : Tendsto (fun n => ∫ x, (f n x - y x)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x) atTop (𝓝 (∫ x, y x * g x)) := by
  have hg' : MemLp g 2 := g.continuous.memLp_of_hasCompactSupport hg
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hv := he.sqrt.mul_const (Real.sqrt (∫ x, g x ^ 2))
  rw [Real.sqrt_zero,zero_mul] at hv
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hv
  have hp : Integrable (fun x => f n x * g x) := (h n).integrable_mul hg'
  have hq : Integrable (fun x => y x * g x) := i.integrable_mul hg'
  rw [← integral_sub hp hq]
  simp_rw [← sub_mul]
  exact lane_pair_bound ((h n).sub i) hg'

end Unified.Laplace30.MarkedGrid
