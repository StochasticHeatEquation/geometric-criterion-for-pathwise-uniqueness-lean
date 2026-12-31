import Unified.TailWalsh
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} {E : Type*} [NormedAddCommGroup E]

def energy (H : ℝ≥0 → Ω → ℝ → E) (t : ℝ≥0) (ω : Ω) :=
  ∫⁻ s in Ioc (0:ℝ) t, ∫⁻ y : ℝ, ‖H s.toNNReal ω y‖ₑ ^ 2

theorem energy_mono (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :
    Monotone (fun t => energy H t ω) :=
  fun _ _ h => lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h))

variable {ι : Type*} [Fintype ι]
    {H : ℝ≥0 → Ω → ℝ → EuclideanSpace ℝ ι}
def coord (H : ℝ≥0 → Ω → ℝ → EuclideanSpace ℝ ι) (i : ι) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  H s ω y i

theorem eNorm_sq (v : EuclideanSpace ℝ ι) :
    ‖v‖ₑ ^ 2 = ∑ i, ENNReal.ofReal ((v i)^2) := by
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (h : ∀ i, PredictableField F (coord H i))

include h in
theorem energy_eq (t : ℝ≥0) (ω : Ω) :
    energy H t ω = ∑ i, pathEnergy (coord H i) t ω := by
  have hm (i : ι) : Measurable (fun p : ℝ × ℝ => ‖coord H i p.1.toNNReal ω p.2 ^ 2‖ₑ) := by
    have hp : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => coord H i p.1.1 p.1.2 p.2) :=
      Measurable.mono (h i) (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
    exact ((hp.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
      measurable_const).prodMk measurable_snd)).pow_const 2).eNorm
  unfold energy pathEnergy
  rw [← lintegral_finsetSum (f := fun i => spatialEnergy (coord H i) ω) _
      (fun i _ => (hm i).lintegral_prod_right')]
  apply lintegral_congr
  intro s
  unfold spatialEnergy
  rw [← lintegral_finsetSum (f := fun i y => ‖coord H i s.toNNReal ω y ^ 2‖ₑ) _
    (fun i _ => (hm i).comp measurable_prodMk_left)]
  apply lintegral_congr
  intro y
  rw [eNorm_sq]
  apply Finset.sum_congr rfl
  intro i _
  exact (Real.eNorm_of_nonneg (sq_nonneg _)).symm

include h in
theorem energy_adapted : Adapted F (energy H) := by
  intro t
  rw [show energy H t = fun ω => ∑ i, pathEnergy (coord H i) t ω from funext (energy_eq h t)]
  exact Finset.measurable_fun_sum _ (fun i _ => (h i).measurable_pathEnergy t)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) (hl : ∀ i, LocallySquareIntegrable P (coord H i))

def Z (W : WhiteNoise P F) (h : ∀ i, PredictableField F (coord H i))
    (hl : ∀ i, LocallySquareIntegrable P (coord H i)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Real.sqrt 2 * localIntegral W (h i) (hl i) t ω

omit [Fintype ι] in
theorem Z_continuous (W : WhiteNoise P F) (h : ∀ i, PredictableField F (coord H i))
    (hl : ∀ i, LocallySquareIntegrable P (coord H i)) (ω : Ω) :
    Continuous (fun t => Z W h hl t ω) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_const.mul
    ((localIntegral_spec W (h i) (hl i)).1.1 ω))

omit [Fintype ι] in
theorem Z_zero (W : WhiteNoise P F) (h : ∀ i, PredictableField F (coord H i))
    (hl : ∀ i, LocallySquareIntegrable P (coord H i)) : Z W h hl 0 = 0 := by
  ext ω i
  change Real.sqrt 2 * localIntegral W (h i) (hl i) 0 ω = 0
  simp [(localIntegral_spec W (h i) (hl i)).2.1]

theorem Z_adapted (W : WhiteNoise P F) (h : ∀ i, PredictableField F (coord H i))
    (hl : ∀ i, LocallySquareIntegrable P (coord H i)) :
    Adapted F (Z W h hl) := by
  intro t
  let : MeasurableSpace Ω := F t
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i =>
    measurable_const.mul (((localIntegral_spec W (h i) (hl i)).2.2.1 t).measurable))

variable {U V : Ω → ℝ≥0}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem stopped_pathEnergy_meas {K : ℝ≥0 → Ω → ℝ → ℝ} (hp : PredictableField F K)
    (hu : IsStoppingTime F (fun ω => (U ω : WithTop ℝ≥0))) (t : ℝ≥0) (ht : ∀ ω, U ω ≤ t) :
    Measurable (fun ω => pathEnergy K (U ω) ω) := by
  suffices (fun ω => pathEnergy K (U ω) ω) = pathEnergy (stopField (fun ω =>
      (U ω : WithTop ℝ≥0)) K) t from this.symm ▸
    (((hp.stopField hu).measurable_pathEnergy t).mono (F.le t) le_rfl)
  funext ω
  unfold pathEnergy
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) (U ω : ℝ)
  · have ht' := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (ht ω)) hs
    rw [indicator_of_mem hs,indicator_of_mem ht']
    simp only [mem_Ioc] at hs
    simp only [spatialEnergy,stopField,WithTop.coe_le_coe,Real.toNNReal_pos,
      Real.toNNReal_le_iff_le_coe,ite_eq_left hs]
  rw [indicator_of_notMem hs]
  by_cases ht' : s ∈ Ioc (0:ℝ) (t:ℝ)
  · rw [indicator_of_mem ht']
    simp only [mem_Ioc] at hs
    simp only [spatialEnergy,stopField,WithTop.coe_le_coe,Real.toNNReal_pos,
      Real.toNNReal_le_iff_le_coe,ite_eq_right hs]
    simp
  rw [indicator_of_notMem ht']

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
include h hl in
theorem energy_finite (t : ℝ≥0) : ∀ᵐ ω ∂P, energy H t ω ≠ ∞ := by
  filter_upwards [ae_all_iff.mpr fun i => hl i t] with ω hw
  rw [energy_eq h]
  exact ENNReal.sum_ne_top.mpr fun i _ => hw i

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
include h hl in
theorem energy_diff (huv : U ≤ V) (t : ℝ≥0) (ht : ∀ ω, V ω ≤ t) :
    ∀ᵐ ω ∂P, (∑ i, (pathEnergy (coord H i) (V ω) ω - pathEnergy (coord H i) (U ω) ω)) =
      energy H (V ω) ω - energy H (U ω) ω := by
  filter_upwards [energy_finite h hl t] with ω hw
  have hn := ne_top_of_le_ne_top hw (energy_mono H ω ((huv ω).trans (ht ω)))
  conv => rhs; rw [energy_eq h,energy_eq h]
  dsimp only at hn
  rw [energy_eq h] at hn
  rw [← ENNReal.add_sub_cancel_left (b := ∑ i, (pathEnergy (coord H i) (V ω) ω -
    pathEnergy (coord H i) (U ω) ω)) hn, ← Finset.sum_add_distrib]
  simp only [add_tsub_cancel_of_le (pathEnergy_mono (coord H _) ω (huv ω))]

theorem stopped_energy_le_on (W : WhiteNoise P F) (h : ∀ i, PredictableField F (coord H i))
    (hl : ∀ i, LocallySquareIntegrable P (coord H i))
    (hu : IsStoppingTime F (fun ω => (U ω : WithTop ℝ≥0)))
    (hv : IsStoppingTime F (fun ω => (V ω : WithTop ℝ≥0)))
    (huv : U ≤ V) (t : ℝ≥0) (ht : ∀ ω, V ω ≤ t)
    {A : Set Ω} (ha : MeasurableSet[hu.measurableSpace] A) :
    (∫⁻ ω in A, ‖Z W h hl (V ω) ω - Z W h hl (U ω) ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω in A, (energy H (V ω) ω - energy H (U ω) ω) ∂P := by
  have hp := (Z_adapted W h hl).stronglyAdapted.isStronglyProgressive_of_continuous
    (Z_continuous W h hl)
  have hm : Measurable (fun ω => Z W h hl (V ω) ω - Z W h hl (U ω) ω) :=
    ((measurable_stoppedValue hp hv).mono hv.measurableSpace_le le_rfl).sub
      ((measurable_stoppedValue hp hu).mono hu.measurableSpace_le le_rfl)
  have he := ae_restrict_of_ae (s:=A) (energy_diff h hl huv t ht)
  rw [← lintegral_congr_ae (f := fun ω => ∑ i, (pathEnergy (coord H i) (V ω) ω -
    pathEnergy (coord H i) (U ω) ω)) (g := fun ω => energy H (V ω) ω - energy H (U ω) ω) he]
  simp only [eNorm_sq]
  erw [lintegral_finsetSum _ (fun i _ =>
    (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp hm).pow_const (2:ℕ)).ennreal_ofReal),
    lintegral_finsetSum _ (fun i _ => (stopped_pathEnergy_meas (h i) hv t ht).sub
      (stopped_pathEnergy_meas (h i) hu t (fun ω => (huv ω).trans (ht ω)))), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Gaussian.stopped_energy_le_on W (h i) (hl i) hu hv huv t ht ha

theorem stopped_energy_le (W : WhiteNoise P F) (h : ∀ i, PredictableField F (coord H i))
    (hl : ∀ i, LocallySquareIntegrable P (coord H i))
    (hu : IsStoppingTime F (fun ω => (U ω : WithTop ℝ≥0)))
    (hv : IsStoppingTime F (fun ω => (V ω : WithTop ℝ≥0)))
    (huv : U ≤ V) (t : ℝ≥0) (ht : ∀ ω, V ω ≤ t) :
    (∫⁻ ω, ‖Z W h hl (V ω) ω - Z W h hl (U ω) ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, (energy H (V ω) ω - energy H (U ω) ω) ∂P := by
  simpa using stopped_energy_le_on W h hl hu hv huv t ht (A:=univ) MeasurableSet.univ

end Unified.Tail
#print axioms Unified.Tail.energy_adapted
#print axioms Unified.Tail.Z_continuous
#print axioms Unified.Tail.Z_zero
#print axioms Unified.Tail.Z_adapted
#print axioms Unified.Tail.stopped_energy_le
#print axioms Unified.Tail.stopped_energy_le_on
