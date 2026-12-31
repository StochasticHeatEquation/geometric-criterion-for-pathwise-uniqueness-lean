import Unified.Theory14.SourceCloud

/-! Adapted from Actual CloudTransform at
0fab9adc54a82d28d8ccf9f74da9679beb8f42db. The intensity here is an
arbitrary sigma-finite measure on the original three coordinates. -/
open Filter Set MeasureTheory Unified.Stable ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Unified.Theory14.Source

variable {δ : Measure Point}
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Patch δ) (w : ι → ℝ)

def probe (z : Point) := ∑ i, (A i).carrier.indicator (fun _ => w i) z
def testCount (ω : Cloud) := ∑ i, w i * tally (A i) ω

theorem probe_meas : Measurable (probe A w) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (A i).measurable

theorem probe_zero {z : Point} (hz : ∀ i, z ∉ (A i).carrier) : probe A w z = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (hz i) _

theorem probe_int :
    Integrable (fun z => wave (probe A w z) - 1) δ := by
  let S := ⋃ i, (A i).carrier
  have hS : MeasurableSet S := MeasurableSet.iUnion fun i => (A i).measurable
  have hfin : δ S ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr fun i _ => (A i).finite)
      (measure_iUnion_fintype_le δ (fun i => (A i).carrier))
  refine ((integrableOn_const (C:=(2:ℝ)) hfin).integrable_indicator hS).mono'
    ((wave_cont.measurable.comp (probe_meas A w)).sub_const 1).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    simpa [wave_unit,one_add_one_eq_two] using norm_sub_le (wave (probe A w z)) 1
  · have hz' : ∀ i, z ∉ (A i).carrier := fun i h => hz (mem_iUnion.mpr ⟨i,h⟩)
    simp [hz,probe_zero A w hz',wave_zero]

variable [SigmaFinite δ]

theorem sum_cumulant (g : Point → ℝ) (hi : Integrable (fun z => wave (g z) - 1) δ) :
    HasSum (fun n => cumulant (chunk δ n) g) (cumulant δ g) := by
  have h := hasSum_integral_measure (show Integrable (fun z => wave (g z) - 1)
      (Measure.sum (fun n => (chunk δ n : Measure Point))) by rwa [chunk_sum])
  rw [chunk_sum] at h
  exact h

theorem cloud_series :
    HasSum (fun n => cumulant (chunk δ n) (probe A w)) (cumulant δ (probe A w)) := by
  exact sum_cumulant _ (probe_int A w)

theorem tally_sum :
    ∀ᵐ ω ∂cloudLaw δ, ∀ᶠ N in atTop,
      testCount A w ω = ∑ n ∈ Finset.range N, collect (probe A w) (ω n) := by
  filter_upwards [ae_all_iff.2 (fun i => tally_finite (A i))] with ω hw
  filter_upwards [eventually_all.mpr hw] with N hN
  simp only [testCount,hN,Nat.cast_sum,Finset.mul_sum,hits_scale]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_comm

theorem cloud_transform :
    (∫ ω, wave (testCount A w ω) ∂cloudLaw δ) = Complex.exp (cumulant δ (probe A w)) := by
  let U := fun (N : ℕ) (ω : Cloud) => wave (∑ n ∈ Finset.range N, collect (probe A w) (ω n))
  have hm := collect_meas (probe_meas A w)
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (μ:=cloudLaw δ)
    (F:=U) (f:=fun ω => wave (testCount A w ω)) (fun _ => 1)
    (fun N => (wave_cont.measurable.comp (Finset.measurable_fun_sum _ fun i _ =>
      hm.comp (measurable_pi_apply i))).aestronglyMeasurable)
    (integrable_const 1) (fun N => ae_of_all _ fun ω => (wave_unit _).le) ?_) ?_
  · filter_upwards [tally_sum A w] with ω h
    exact tendsto_const_nhds.congr' (h.mono fun _ hn => congrArg wave hn)
  · refine (Complex.continuous_exp.continuousAt.tendsto.comp
      (cloud_series A w).tendsto_sum_nat).congr (fun N => ?_)
    simp only [Function.comp_apply,Complex.exp_sum,U,cloudLaw,
      wave_product (fun i => batch (chunk δ i)) (g:=fun _ => collect (probe A w)) (fun _ => hm),
      batch_exponent _ (probe_meas A w)]

omit [SigmaFinite δ] in
theorem probe_single (D : Patch δ) (t : ℝ) :
    probe (fun _ : Unit => D) (fun _ => t) = D.carrier.indicator (fun _ => t) := by
  ext z
  simp [probe]

theorem tally_transform (D : Patch δ) (t : ℝ) :
    (∫ ω, wave (t * tally D ω) ∂cloudLaw δ) =
      Complex.exp (cumulant δ (D.carrier.indicator (fun _ => t))) := by
  simpa [testCount,probe_single] using
    cloud_transform (fun _ : Unit => D) (fun _ => t)

theorem tally_law (D : Patch δ) :
    (cloudLaw δ).map (tally D) = poissonMeasure (δ D.carrier).toNNReal := by
  apply identify_count (tally_meas D)
  intro t
  rw [tally_transform,cumulant_indicator _ D.measurable]
  rfl

end Unified.Theory14.Source
