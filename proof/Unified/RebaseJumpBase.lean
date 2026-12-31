import Unified.RegularCoupling
import Mathlib.Probability.ConditionalProbability

/-! A dominated change of probability preserving the marked random measure
preserves its compensated integrals. The convergence uses outer probabilities. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F G : Filtration ℝ≥0 m}
    {a : Index} {D : MarkedPRM a P F} {V : MarkedPRM a Q G}
    {I : ℝ≥0 → Ω → ℝ} {c : ℝ≥0∞}

theorem integral_dominated {H : Ω → Point → ℝ} (hc : c < ∞)
    (hQ : Q ≤ c • P) (hv : V.N = D.N) (hi : IsIntegral D H I) : IsIntegral V H I := by
  intro T ε hε
  rw [hv]
  have hu := ENNReal.Tendsto.const_mul (hi T ε hε) (Or.inr hc.ne)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) (fun _ => hQ _)

theorem compensated_dominated [F.IsComplete P] [G.IsComplete Q] [G.IsRightContinuous]
    {g : Ω × Point → ℝ} (hFG : F ≤ G) (hc : c < ∞)
    (hQ : Q ≤ c • P) (hv : V.N = D.N) (hi : Compensated D g I) : Compensated V g I := by
  have hp : F.predictable ≤ G.predictable :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => measurableSet_predictable_singleton_bot_prod (hFG _ A hA))
      (fun i A hA => measurableSet_predictable_Ioi_prod (hFG i A hA))
  have hm : MarkedPredictable G g :=
    Measurable.mono hi.predictable (MeasurableSpace.prod_mono hp le_rfl) le_rfl
  exact (integral_dominated hc hQ hv hi.isIntegral).compensated hm
    (fun T => (Measure.absolutelyContinuous_of_le_smul hQ).ae_le (hi.localCost T))

variable (D)

/-- Time zero can be removed from each count without changing its version. -/
theorem count_delete_zero (A : Window a) :
    D.count A =ᵐ[P] D.count (window 0 A) := by
  have hm : MeasurableSet {p : Point | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  filter_upwards [D.version A,D.version (window 0 A),
    D.N_null_of_intensity_null hm (time_fibre_null a 0)] with ω ha hb hz
  have he : D.N ω A.carrier = D.N ω (window 0 A).carrier := by
    apply measure_congr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp
    have hh : 0 < p.1 := lt_of_le_of_ne bot_le (Ne.symm hp)
    change p ∈ A.carrier ↔ p ∈ translate 0 '' (A.carrier ∩ {p : Point | 0 < p.1})
    constructor
    · exact fun hw => ⟨p,⟨hw,hh⟩,by simp [translate]⟩
    · rintro ⟨q,hq,rfl⟩
      simpa [translate] using hq.1
  exact_mod_cast ha.symm.trans (he.trans hb)

theorem futureCounts_le (s : ℝ≥0) : futureCounts D.count s ≤ m :=
  iSup_le fun A => (D.measurable A.val).comap_le

theorem counts_after_zero {ι : Type*} (A : ι → Window a) :
    Indep (F 0) (MeasurableSpace.comap (profile D.count (fun i => window 0 (A i))) inferInstance) P := by
  refine indep_of_indep_of_le (D.future 0) le_rfl ?_
  unfold MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  refine iSup_le fun i => ?_
  exact le_iSup (fun B : after a 0 => MeasurableSpace.comap (D.count B.val) inferInstance)
    ⟨window 0 (A i),window_after 0 _⟩

end Unified.Shift
