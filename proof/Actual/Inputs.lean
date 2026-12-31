import Actual.PulseTime
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Stable
open scoped CompactlySupported

variable {k : ℕ} {t : ℝ} {ν : Measure Point} {T : ℝ≥0} {w : Point → ℝ}

def initial (μ : FiniteMeasure ℝ) (hk : 0 < k) : Pulse (volume : Measure ℝ) where
  s := fun _ => 0
  y := id
  w := HeatStart.evolve μ (1/(k:ℝ))
  time := measurable_const
  site := measurable_id
  weight := by
    apply Continuous.measurable
    exact continuous_iff_continuousAt.mpr (fun x =>
      (HeatStart.joint_continuous μ (by positivity : 0 < 1/(k:ℝ)) x).comp
        (show ContinuousAt (fun y : ℝ => (1/(k:ℝ),y)) x from continuousAt_const.prodMk_nhds continuousAt_id))
  finite := HeatStart.integrable μ (by positivity)

theorem initial_heat (μ : FiniteMeasure ℝ) (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    density (initial μ hk) t x = HeatStart.evolve μ (t+1/(k:ℝ)) x := by
  rw [← HeatStart.semigroup μ ht (by positivity)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [emission,initial,id_eq,NNReal.coe_zero,sub_zero]
  rw [← neg_sub x y,heatKernel_neg]

theorem initial_mass (μ : FiniteMeasure ℝ) (hk : 0 < k) (ht : 0 < t) (f : ℝ →ᵇ ℝ) :
    accumulated (initial μ hk) f t = ∫ y, HeatStart.evolve μ (1/(k:ℝ)) y * f y := by
  apply integral_congr_ae
  filter_upwards with y
  simp [initial,ht.le,mul_comm]

/-- Ordinary integration against the observed measure or its intensity.
The zero-lag heat kernel vanishes, hence the field uses strict past marks. -/
def shot (ν : Measure Point) (w : Point → ℝ) (t x : ℝ) :=
  ∫ z, heatKernel (t-z.1) (x-z.2.1) * ((Ioi (0:ℝ≥0)).indicator (fun _ => w z) z.1) ∂ν

def source (hw : Measurable w) (hi : Integrable (activeValue w 1 T) ν) : Pulse ν where
  s := Prod.fst
  y := fun z => z.2.1
  w := activeValue w 1 T
  time := measurable_fst
  site := measurable_fst.comp measurable_snd
  weight := by
    have hb : Measurable (block 0 T (1:ℝ →ᵇ ℝ)) := by
      have hn := (block_good 0 T 1 (1:ℝ →ᵇ ℝ)).1
      simp only [one_mul] at hn
      exact hn
    exact (hb.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul hw
  finite := hi

theorem source_heat (hw : Measurable w) (hi : Integrable (activeValue w 1 T) ν)
    (ht : t ≤ (T:ℝ)) (x : ℝ) :
    density (source hw hi) t x = shot ν w t x := by
  apply integral_congr_ae
  filter_upwards with z
  simp only [emission,source,activeValue,block,← neg_sub x z.2.1,heatKernel_neg]
  by_cases hz : z.1 ≤ T
  · simp [hz,indicator]
  · have h0 : ¬ 0 < t - (z.1:ℝ) := not_lt.mpr (sub_nonpos.mpr
      (ht.trans (NNReal.coe_le_coe.mpr (le_of_not_ge hz))))
    simp [heatKernel,h0]

theorem source_mass (hw : Measurable w) (hi : Integrable (activeValue w 1 T) ν)
    (ht : t ∈ Ioc 0 (T:ℝ)) (f : ℝ →ᵇ ℝ) :
    accumulated (source hw hi) f t = finiteAt ν w f t := by
  apply integral_congr_ae
  filter_upwards with z
  have h : z.1 ≤ t.toNNReal ↔ (z.1:ℝ) ≤ t := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ ht.1.le]
  by_cases hz : (z.1:ℝ) ≤ t
  · have hu := NNReal.coe_le_coe.mp (hz.trans ht.2)
    simp [source,activeValue,block,indicator,h,hz,hu,ite_mul,mul_ite]
  · simp [source,block,h,hz]

end SHEClosed.Actual.Limit
