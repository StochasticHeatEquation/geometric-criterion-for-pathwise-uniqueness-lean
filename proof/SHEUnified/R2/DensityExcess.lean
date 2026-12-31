import Unified.Theory10.SourceDual
import Unified.Local20.CapPhysical
import Unified.HeatContinuity

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10

/-- Positive part, so the chosen representative is everywhere nonnegative
although the given domination only holds almost everywhere. -/
def excess_density
    {Ω : Type*} (q r : Ω × ℝ≥0 × ℝ → ℝ) (z : Ω × ℝ≥0 × ℝ) : ℝ := max (r z - q z) 0

theorem density_difference_data
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    (hq : Density F P T q) (hr : Density F P T r)
    (sq : ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ))
    (sr : ∀ᵐ ω ∂P, MemLp (fun p => r (ω,p)) 2 (box T univ))
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, q (ω,p) ≤ r (ω,p)) :
    Density F P T (excess_density q r) ∧ (∀ z, 0 ≤ excess_density q r z) ∧
    (∀ᵐ ω ∂P, MemLp (fun p => excess_density q r (ω,p)) 2 (box T univ)) ∧
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, r (ω,p) = q (ω,p) + excess_density q r (ω,p) := by
  have he : ∀ᵐ ω ∂P, (fun p => r (ω,p) - q (ω,p)) =ᵐ[box T univ]
      (fun p => excess_density q r (ω,p)) := by
    filter_upwards [ho] with ω hw
    filter_upwards [hw] with p h
    exact (max_eq_left (sub_nonneg.mpr h)).symm
  refine ⟨⟨(hr.meas.sub hq.meas).max measurable_const,
    fun t ht y => ((hr.known t ht y).sub (hq.known t ht y)).max measurable_const,?_⟩,
    fun _ => le_max_right _ _,?_,?_⟩
  · filter_upwards [hr.mass,hq.mass,he] with ω h1 h2 h3 using (h1.sub h2).congr h3
  · filter_upwards [sr,sq,he] with ω h1 h2 h3 using (h1.sub h2).ae_eq h3
  filter_upwards [he] with ω hw
  filter_upwards [hw] with p h
  rw [← h]
  ring

/-- The reflected kernel in sourceFlow belongs to L² on every prefix.
The time-zero and diagonal fibres are dealt with by the strip measure. -/
theorem source_kernel_square
    (S : ℝ≥0) (x : ℝ) :
    MemLp (fun z : ℝ≥0 × ℝ => heatKernel ((S:ℝ) - z.1) (z.2 - x)) 2 (box S univ) := by
  have h : MemLp (convolutionKernel S x) 2 (Clock.spaceTime S) := by
    rw [Conv.spaceTime_eq]
    exact (HeatContinuity.kernel_L2 S.coe_nonneg x).mono_measure Measure.restrict_le_self
  rw [← Local20.Cap.map_box,Local20.Cap.embedding.memLp_map_measure_iff] at h
  refine h.ae_eq ?_
  change ∀ᵐ z ∂box S univ, convolutionKernel S x (Local20.Cap.embed z) =
    heatKernel ((S:ℝ) - z.1) (z.2 - x)
  filter_upwards [box_strict S,ae_restrict_mem
    (measurableSet_Ioc.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)))] with z hz h0
  have he : 0 < (z.1 : ℝ) ∧ (z.1 : ℝ) < S :=
    ⟨NNReal.coe_pos.mpr h0.1.1,NNReal.coe_lt_coe.mpr hz⟩
  change (if 0 < (z.1 : ℝ) ∧ (z.1 : ℝ) < S then
    heatKernel ((S:ℝ) - z.1) (x - z.2) else 0) = _
  rw [if_pos he,← neg_sub z.2 x,heatKernel_neg]

/-- The same exceptional sample set works for every deterministic
observation point in the strip, including all spatial positions. -/
theorem density_difference_flow
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    {q r : Ω × ℝ≥0 × ℝ → ℝ}
    (sq : ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ))
    (sr : ∀ᵐ ω ∂P, MemLp (fun p => r (ω,p)) 2 (box T univ))
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, q (ω,p) ≤ r (ω,p)) :
    ∀ᵐ ω ∂P, ∀ p : ℝ × ℝ, p.1 ∈ Ioc (0:ℝ) (T:ℝ) →
      sourceFlow r ω p = sourceFlow q ω p + sourceFlow (excess_density q r) ω p := by
  filter_upwards [sq,sr,ho] with ω hq hr hw
  intro p hp
  have hS : p.1.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hp.1.le]
    exact hp.2
  let k : ℝ≥0 × ℝ → ℝ := fun z => heatKernel (p.1 - z.1) (z.2 - p.2)
  have hk : MemLp k 2 (box p.1.toNNReal univ) := by
    have h := source_kernel_square p.1.toNNReal p.2
    rw [Real.coe_toNNReal _ hp.1.le] at h
    exact h
  have hsub := box_mono hS univ
  have hi : Integrable (fun z => r (ω,z) * k z) (box p.1.toNNReal univ) :=
    (hr.mono_measure hsub).integrable_mul hk
  have hj : Integrable (fun z => q (ω,z) * k z) (box p.1.toNNReal univ) :=
    (hq.mono_measure hsub).integrable_mul hk
  apply (sub_eq_iff_eq_add').mp
  unfold sourceFlow
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [ae_mono hsub hw] with z hz
  simp only [excess_density,max_eq_left (sub_nonneg.mpr hz),k,sub_mul]

theorem density_difference_read
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {S T : ℝ≥0} {q r : Ω × ℝ≥0 × ℝ → ℝ} {f : ℝ≥0 × ℝ → ℝ} {B : ℝ}
    (hS : S ≤ T) (hq : Density F P T q) (hr : Density F P T r)
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, q (ω,p) ≤ r (ω,p))
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) :
    ∀ᵐ ω ∂P, sourceRead S f r ω = sourceRead S f q ω +
      sourceRead S f (excess_density q r) ω := by
  filter_upwards [source_mem hS hq hf hB,source_mem hS hr hf hB,ho] with ω hq' hr' hw
  apply (sub_eq_iff_eq_add').mp
  unfold sourceRead
  rw [← integral_sub hr' hq']
  apply integral_congr_ae
  filter_upwards [ae_mono (box_mono hS univ) hw] with z hz
  simp only [excess_density,max_eq_left (sub_nonneg.mpr hz),sub_mul]

end SHEUnified.R2
