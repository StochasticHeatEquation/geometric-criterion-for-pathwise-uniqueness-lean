import L14Increment.Laplace
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

def back (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) :=
  onTime t (fun s => (f.flow (r-s)).f)

theorem back_good (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) : Mild.Good (back f r t) := by
  have e : back f r t = (Prod.fst ⁻¹' Ioc 0 t).indicator
      (fun z : ℝ≥0 × ℝ => (f.flow (r-z.1)).f z.2) := by
    ext z
    by_cases h : z.1 ∈ Ioc 0 t <;> simp [back,onTime,h]
  obtain ⟨hm,M,hM⟩ := f.flow_good r
  rw [e]
  refine ⟨hm.indicator (measurable_fst measurableSet_Ioc),M,fun z => ?_⟩
  by_cases h : z.1 ∈ Ioc 0 t
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc 0 t from h)]
    exact hM z
  rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc 0 t from h),norm_zero]
  exact (norm_nonneg _).trans (hM z)

theorem back_pos (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) (z) : 0 ≤ back f r t z :=
  indicator_nonneg (fun _ _ => (f.flow _).pos _) _

theorem back_within (f : Resolve.Probe) (r : ℝ) (ht : t < N) :
    Limit.Within N (back f r t) :=
  by
    intro z hz
    unfold back onTime
    rw [indicator_of_notMem (show z.1 ∉ Ioc 0 t from fun h => hz ⟨h.1,h.2.trans_lt ht⟩)]

def start (μ : FiniteMeasure ℝ) (k : ℕ) (f : Resolve.Probe) (r : ℝ) :=
  ∫ y, HeatStart.evolve μ (1/(k:ℝ)) y * (f.flow r).f y

theorem start_eq (μ : FiniteMeasure ℝ) (hk : 0 < k) (f : Resolve.Probe) (hr : (t:ℝ) < r) :
    Limit.response (Limit.initial μ hk) (f.flow (r-t)).f t = start μ k f r := by
  apply integral_congr_ae
  filter_upwards with y
  simp only [Limit.signal,Limit.initial,id_eq,NNReal.coe_zero,sub_zero,
    indicator_of_mem (mem_Ici.mpr t.coe_nonneg),f.flow_heat hr,mul_comm]

theorem response_eq {ν : Measure Point} {w : Point → ℝ}
    (hw : Measurable w) (hi : Integrable (activeValue w 1 t) ν)
    (f : Resolve.Probe) (hr : (t:ℝ) < r) :
    Limit.response (Limit.source hw hi) (f.flow (r-t)).f t = finiteRead ν w (back f r t) := by
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z.1 ∈ Ioc 0 t
  · have hz := NNReal.coe_le_coe.mpr h.2
    simp only [Limit.signal,Limit.source,activeValue,block,back,onTime,indicator_of_mem h,
      indicator_of_mem (mem_Ici.mpr hz),f.flow_comp (sub_pos.mpr hr) (sub_nonneg.mpr hz),
      show (t:ℝ)-z.1+(r-t) = r-z.1 by ring,show (1:ℝ →ᵇ ℝ) z.2.1 = (1:ℝ) from rfl,one_mul]
  simp [Limit.signal,Limit.source,activeValue,block,back,onTime,h]

theorem no_atom (D : MarkedPRM a P F) (L : Limit.Layer a k) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂observed D L ω, z.1 ≠ t := by
  filter_upwards [D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst
      measurable_const) (time_fibre_null a t)] with ω e
  apply (ae_map_iff (Limit.relabel_meas L).aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_const).compl).mpr
  exact ae_restrict_of_ae (show ∀ᵐ z : Point ∂D.N ω, z.1 ≠ t from
    ae_iff.mpr (by simpa using e))

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.back_good
#print axioms SHEUnified.L14Increment.back_pos
#print axioms SHEUnified.L14Increment.back_within
#print axioms SHEUnified.L14Increment.start_eq
#print axioms SHEUnified.L14Increment.response_eq
#print axioms SHEUnified.L14Increment.no_atom
