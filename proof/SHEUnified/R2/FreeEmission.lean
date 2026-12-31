import Unified.Theory10.Source
import Unified.ConvPair

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Conv
open scoped Unified.Conv

def columnValue
    (T : ℝ≥0) (z : ℝ≥0 × ℝ) (p : ℝ × ℝ) :=
  if (z.1 : ℝ) < p.1 ∧ p.1 < (T : ℝ)
    then heatKernel (p.1-z.1) (z.2-p.2) else 0

theorem column_measurable
    (T : ℝ≥0) : Measurable (Function.uncurry (columnValue T)) := by
  have ht : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ × ℝ => (z.1.1 : ℝ)) := by fun_prop
  have hr : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ × ℝ => z.2.1) := measurable_snd.fst
  have ha : MeasurableSet {z : (ℝ≥0 × ℝ) × ℝ × ℝ | (z.1.1 : ℝ) < z.2.1 ∧ z.2.1 < T} :=
    (measurableSet_lt ht hr).inter (measurableSet_lt hr measurable_const)
  unfold Function.uncurry columnValue heatKernel
  refine Measurable.ite ha ?_ measurable_const
  refine Measurable.ite (measurableSet_lt measurable_const (hr.sub ht)) ?_ measurable_const
  fun_prop

theorem open_clock_strip
    (T : ℝ≥0) : Clock.spaceTime T =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (0:ℝ) T ×ˢ univ) := by
  rw [Clock.spaceTime,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict,Measure.restrict_univ]

def measureOutput
    (T s : ℝ≥0) (μ : FiniteMeasure ℝ) : Space :=
  ∫ y, Conv.atom T s y ∂μ.toMeasure

theorem measure_output_ae
    (T s : ℝ≥0) (μ : FiniteMeasure ℝ) :
    ⇑(measureOutput T s μ) =ᵐ[Clock.spaceTime T]
      fun p => if s < p.1.toNNReal then HeatStart.evolve μ (p.1-s) p.2 else 0 := by
  let V (z : ℝ × ℝ × ℝ) := columnValue T (s,z.1) z.2
  have hm : Measurable V := (column_measurable T).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hv (y : ℝ) : (fun p => V (y,p)) =ᵐ[volume] Conv.atom T s y :=
    (Conv.atom_ae T s y).symm
  have he := Parametric.integral_ae (Conv.atom_integrable T s μ) hm hv
  rw [open_clock_strip]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
    ae_restrict_of_ae he] with p hp hep
  refine hep.symm.trans ?_
  have heq : s < p.1.toNNReal ↔ (s : ℝ) < p.1 := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hp.1.1.le]
  by_cases h : (s : ℝ) < p.1
  · rw [if_pos (heq.mpr h)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [V,columnValue,ite_eq_left (And.intro h hp.1.2)]
    rw [← neg_sub p.2 y,heatKernel_neg]
  simp [V,columnValue,h,heq]

theorem measure_output_read
    (T s : ℝ≥0) (x : Space) (μ : FiniteMeasure ℝ) :
    ⟪x,measureOutput T s μ⟫ = ∫ y, ⟪x,Conv.atom T s y⟫ ∂μ.toMeasure := by
  rw [measureOutput,← integral_inner (Conv.atom_integrable T s μ)]

def densityOutput
    (T : ℝ≥0) (q : ℝ≥0 × ℝ → ℝ) : Space :=
  ∫ z, q z • Conv.atom T z.1 z.2 ∂box T univ

theorem density_output_int
    {T : ℝ≥0} {q : ℝ≥0 × ℝ → ℝ} (hq : Integrable q (box T univ)) :
    Integrable (fun z => q z • Conv.atom T z.1 z.2) (box T univ) := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd T
  exact hq.smul_bdd C (Conv.measurable_atom T).aestronglyMeasurable
    (ae_of_all _ fun z => hC z.1 z.2)

theorem density_output_read
    {T : ℝ≥0} {q : ℝ≥0 × ℝ → ℝ} (hq : Integrable q (box T univ)) (x : Space) :
    ⟪x,densityOutput T q⟫ = ∫ z, q z * ⟪x,Conv.atom T z.1 z.2⟫ ∂box T univ := by
  rw [densityOutput,← integral_inner (density_output_int hq)]
  simp only [real_inner_smul_right]

theorem density_output_ae
    {T : ℝ≥0} {q : ℝ≥0 × ℝ → ℝ} (hm : Measurable q) (hq : Integrable q (box T univ)) :
    ⇑(densityOutput T q) =ᵐ[Clock.spaceTime T] fun p =>
      ∫ z, q z * heatKernel (p.1-z.1) (z.2-p.2) ∂box p.1.toNNReal univ := by
  let V (z : (ℝ≥0 × ℝ) × ℝ × ℝ) := q z.1 * columnValue T z.1 z.2
  have hv : Measurable V := (hm.comp measurable_fst).mul (column_measurable T)
  have hk (z : ℝ≥0 × ℝ) : (fun p => V (z,p)) =ᵐ[volume] ⇑(q z • Conv.atom T z.1 z.2) := by
    filter_upwards [Conv.atom_ae T z.1 z.2,Lp.coeFn_smul (q z) (Conv.atom T z.1 z.2)] with p he hs
    rw [hs,Pi.smul_apply,he,smul_eq_mul]
    rfl
  have he := Parametric.integral_ae (density_output_int hq) hv hk
  rw [open_clock_strip]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
    ae_restrict_of_ae he] with p hp hep
  refine hep.symm.trans ?_
  have hle : p.1.toNNReal ≤ T := by simpa using Real.toNNReal_mono hp.1.2.le
  have hrestr : (box T univ).restrict (Ioc 0 p.1.toNNReal ×ˢ univ) =
      box p.1.toNNReal univ := by
    unfold box
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
      inter_eq_left.mpr (Set.prod_mono (Ioc_subset_Ioc_right hle) Subset.rfl)]
  rw [← hrestr,← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  by_cases h : z.1 ≤ p.1.toNNReal
  · rw [indicator_of_mem (show z ∈ Ioc 0 p.1.toNNReal ×ˢ (univ : Set ℝ) from
      ⟨⟨hz.1.1,h⟩,trivial⟩)]
    have h' : (z.1 : ℝ) ≤ p.1 := by
      simpa only [Real.coe_toNNReal _ hp.1.1.le] using NNReal.coe_le_coe.mpr h
    rcases h'.eq_or_lt with h'|h'
    · simp [V,columnValue,h',heatKernel]
    simp only [V,columnValue,ite_eq_left (And.intro h' hp.1.2)]
  rw [indicator_of_notMem (show z ∉ Ioc 0 p.1.toNNReal ×ˢ (univ : Set ℝ) from
    fun e => h e.1.2)]
  have h' : ¬ (z.1 : ℝ) < p.1 := fun e => h (NNReal.coe_le_coe.mp
    (by rw [Real.coe_toNNReal _ hp.1.1.le]; exact e.le))
  simp [V,columnValue,h']

end SHEUnified.R2
