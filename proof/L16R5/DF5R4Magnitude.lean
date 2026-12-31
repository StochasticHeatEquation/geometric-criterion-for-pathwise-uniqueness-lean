import L16R5.DF5R4Scale
import L16R5.DF5R4Affine

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open SHEUnified.Group11.Fibre.DF5
open Unified.Local17
set_option maxHeartbeats 340000
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Driver}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {k h γ ρ : ℝ} {x : ℝ} {Φ : FiniteMeasure ℝ → ℝ}


def raw4 (u v : Paths.Field Ω) (γ : ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  min 1 (|(u p.1.toNNReal ω p.2 : ℝ) - v p.1.toNNReal ω p.2|^γ)

theorem raw_meas (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (γ : ℝ) :
    Measurable (Function.uncurry (raw4 u v γ)) := by
  have h (w : Paths.Field Ω) (pw : Paths.PredictableField F.predictable w) :
      Measurable (fun p : Ω × (ℝ × ℝ) => (w p.2.1.toNNReal p.1 p.2.2 : ℝ)) := by
    have m₀ := zoomHeightMeasurable pw 1 0 0 0
    change Measurable (fun p : Ω × (ℝ × ℝ) => zoomHeight w 1 0 0 0 p.1 p.2) at m₀
    simpa only [zoomHeight,height,zero_add,one_mul,Real.sqrt_one,Real.one_rpow] using m₀
  exact measurable_const.min ((continuous_abs.measurable.comp ((h u pu).sub (h v pv))).pow_const γ)

private theorem at_sample {f : Ω → ℝ × ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (ω : Ω) : Measurable (f ω) := by
  have hm : Measurable (fun p : ℝ × ℝ => (ω,p)) := measurable_const.prodMk measurable_id
  exact hf.comp hm

theorem raw_reg (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (γ : ℝ) (ω : Ω) : reg4 (raw4 u v γ ω) := by
  constructor
  · exact at_sample (f:=raw4 u v γ) (raw_meas pu pv γ) ω
  intro p
  unfold raw4
  rw [mem_Icc]
  exact ⟨le_min zero_le_one (Real.rpow_nonneg (abs_nonneg _) _),min_le_left _ _⟩

theorem raw_int (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (γ a b c d : ℝ) :
    Integrable (fun ω => ∫ p, raw4 u v γ ω p ∂rectM a b c d) P := by
  have h : Integrable (Function.uncurry (raw4 u v γ)) (P.prod (rectM a b c d)) :=
    (integrable_const (1:ℝ)).mono' (raw_meas pu pv γ).aestronglyMeasurable
      (ae_of_all _ fun p =>
        let e := (raw_reg pu pv γ p.1).2 p.2
        (Real.norm_of_nonneg e.1).trans_le e.2)
  exact h.integral_prod_left

omit [IsProbabilityMeasure P] in
theorem raw_occ (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (γ : ℝ) (n : ℕ) :
    unitOccupation P u v γ n =
      ∫ ω, ∫ p, raw4 u v γ ω p ∂rectM 0 (401/402) (-(n:ℝ)) n ∂P := by
  apply integral_congr_ae
  filter_upwards with ω
  exact (integral_prod _ (rect_int (raw_reg pu pv γ ω) _ _ _ _)).symm

def stretch (k γ : ℝ) := max 1 (((402:ℝ)^k)^γ)

theorem stretch_pos (k γ : ℝ) : 0 < stretch k γ := zero_lt_one.trans_le (le_max_left _ _)

theorem stretch_cap (a b k γ : ℝ) :
    min 1 (|(402:ℝ)^k*a - (402:ℝ)^k*b|^γ) ≤ stretch k γ * min 1 (|a-b|^γ) := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (402:ℝ)^k),
    Real.mul_rpow (by positivity) (abs_nonneg _),mul_min_of_nonneg _ _ (stretch_pos k γ).le,
    mul_one]
  exact le_min ((min_le_left _ _).trans (le_max_left _ _))
    ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

def look4 (p : ℝ × ℝ) : ℝ × ℝ := (400/402 + (1/402)*p.1,0+(Real.sqrt 402)⁻¹*p.2)

omit m in
theorem scaled_height (hh : 0 < h) (k x : ℝ) (u : Paths.Field Ω) (ω : Ω)
    (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    zoomHeight u h k (400*h) x ω p =
      (402:ℝ)^k * (Zoom.field (τ₄ h) k x u (look4 p).1.toNNReal ω (look4 p).2 : ℝ) := by
  have ht : τ₄ h * (look4 p).1.toNNReal = (400*h + h*p.1).toNNReal := by
    rw [← Zoom.time_coe _ (by unfold look4; dsimp; positivity : 0 ≤ (look4 p).1), τ₄_coe hh]
    congr 1
    unfold look4
    dsimp
    ring
  have hy : Real.sqrt (τ₄ h) * (look4 p).2 = Real.sqrt h * p.2 := by
    rw [τ₄_coe hh,Real.sqrt_mul (by norm_num)]
    simp only [look4,zero_add]
    have : Real.sqrt 402 ≠ 0 := by positivity
    field_simp
  rw [Zoom.field,NNReal.coe_mul,ht,hy,τ₄_coe hh,Real.coe_toNNReal _ (by positivity),
    Real.mul_rpow (by norm_num) hh.le,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 402)]
  unfold zoomHeight height
  have : (402:ℝ)^k ≠ 0 := by positivity
  field_simp

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.raw_meas
#print axioms CriticalGeometry.DF5.raw_meas
#check @CriticalGeometry.DF5.raw_reg
#print axioms CriticalGeometry.DF5.raw_reg
#check @CriticalGeometry.DF5.raw_int
#print axioms CriticalGeometry.DF5.raw_int
#check @CriticalGeometry.DF5.raw_occ
#print axioms CriticalGeometry.DF5.raw_occ
#check @CriticalGeometry.DF5.stretch_pos
#print axioms CriticalGeometry.DF5.stretch_pos
#check @CriticalGeometry.DF5.stretch_cap
#print axioms CriticalGeometry.DF5.stretch_cap
#check @CriticalGeometry.DF5.scaled_height
#print axioms CriticalGeometry.DF5.scaled_height
