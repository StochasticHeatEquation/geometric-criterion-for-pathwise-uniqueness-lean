import Actual.ObservationTest
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] measure_borel measure_countable

/-- Include a pulse at its exact birth in the right value, and exclude
it from the left value. -/
def cutoff (right : Bool) (t : ℝ≥0) := if right then Ioc 0 t else Ioo 0 t

def endTest (right : Bool) (t : ℝ≥0) (f : ℝ →ᵇ ℝ) : Test :=
  fun z => (cutoff right t).indicator (fun s => Mild.heat f (t-s : ℝ) z.2) z.1

theorem end_good (right : Bool) (t : ℝ≥0) (f : ℝ →ᵇ ℝ) : Good (endTest right t f) := by
  have hm : MeasurableSet (cutoff right t) := by
    cases right
    · exact measurableSet_Ioo
    exact measurableSet_Ioc
  have hc : Continuous (fun z : ℝ≥0 × ℝ => Mild.heat f (t-z.1 : ℝ) z.2) :=
    (Mild.heat_cont f).comp ((continuous_const.sub
      (NNReal.continuous_coe.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨?_,‖f‖,fun z => ?_⟩
  · exact hc.measurable.indicator (measurable_fst hm)
  by_cases h : z.1 ∈ cutoff right t
  · exact (congrArg norm (indicator_of_mem h _)).le.trans (Mild.heat_bound f _ _)
  simp [endTest,h]

theorem end_within {n : ℕ} (ht : t < n) (f : ℝ →ᵇ ℝ) : Within n (endTest true t f) :=
  fun _ hz => indicator_of_notMem (s:=Ioc 0 t) (fun h => hz ⟨h.1,h.2.trans_lt ht⟩) _

theorem end_meets {l : Filter ℝ≥0} (right : Bool) (t : ℝ≥0)
    (ht : l ≤ 𝓝 t) (hs : ∀ᶠ r in l, if right then t < r else r < t)
    (z : ℝ≥0 × ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun r => endTest true r f z) l (𝓝 (endTest right t f z)) := by
  have he : ∀ᶠ r in l, z.1 ∈ cutoff true r ↔ z.1 ∈ cutoff right t := by
    rcases lt_trichotomy z.1 t with hz|hz|hz
    · filter_upwards [ht (lt_mem_nhds hz)] with r hr
      cases right <;> simp [cutoff,hz,hz.le,(show z.1 < r from hr).le]
    · filter_upwards [hs] with r hr
      cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;>
        simp [cutoff,hz,hr.le,hr.not_ge]
    filter_upwards [ht (gt_mem_nhds hz)] with r hr
    cases right <;> simp [cutoff,hz.not_ge,hz.not_gt,(show r < z.1 from hr).not_ge]
  by_cases h : z.1 ∈ cutoff right t
  · have hc : Continuous (fun r : ℝ≥0 => Mild.heat f (r-z.1 : ℝ) z.2) :=
      (Mild.heat_cont f).comp ((NNReal.continuous_coe.sub continuous_const).prodMk continuous_const)
    rw [endTest,indicator_of_mem h]
    exact ((hc.tendsto t).mono_left ht).congr' (he.mono fun r hr =>
      (indicator_of_mem (hr.mpr h) _).symm)
  rw [endTest,indicator_of_notMem h]
  exact tendsto_const_nhds.congr' (he.mono fun r hr =>
    (indicator_of_notMem (mt hr.mp h) _).symm)

variable {ν : Measure Point} {w : Point → ℝ}

theorem read_side {l : Filter ℝ≥0} [l.IsCountablyGenerated] (right : Bool) (t : ℝ≥0)
    (ht : l ≤ 𝓝 t) (hs : ∀ᶠ r in l, if right then t < r else r < t)
    (hw : Measurable w) (hi : ∀ T, Integrable (activeValue w 1 T) ν) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun r => finiteRead ν w (endTest true r f)) l
      (𝓝 (finiteRead ν w (endTest right t f))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖f‖ * ‖activeValue w 1 (t+1) z‖)
    (Eventually.of_forall fun r => (((end_good true r f).1.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul hw).aestronglyMeasurable)
    ?_ ((hi _).norm.const_mul _) (ae_of_all _ fun z =>
      (end_meets right t ht hs (z.1,z.2.1) f).mul_const _)
  filter_upwards [ht (gt_mem_nhds (show t < t+1 from lt_add_one _))] with r hr
  filter_upwards with z
  by_cases h : z.1 ∈ Ioc 0 r
  · have hh : z.1 ∈ Ioc 0 (t+1) := ⟨h.1,h.2.trans (show r < t+1 from hr).le⟩
    simp only [endTest,cutoff,↓reduceIte,indicator_of_mem h,activeValue,block,indicator_of_mem hh,
      show (1 : ℝ →ᵇ ℝ) z.2.1 = 1 from rfl,one_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (Mild.heat_bound f _ _) (norm_nonneg _)
  simp [endTest,cutoff,h]
  positivity

end SHEClosed.Actual.Slice
