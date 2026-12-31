import Unified.Theory10.Augmentation

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

/-- Cut a predictable cell without changing its coefficient event. -/
def keep (B : Window a) (b : Block a F) : Block a F where
  start := b.start
  event := b.event
  known := b.known
  cell := b.cell.take B.carrierᶜ B.measurable.compl
  after p h := b.after p h.1

def drift (B : Window a) (b : Block a F) : Ω → ℝ :=
  b.event.indicator (fun _ => (intensity a).real (b.cell.carrier ∩ B.carrier))

theorem block_transfer (B : Window a) (b : Block a F) :
    b.increment D =ᵐ[P[|absent D B]] (keep B b).increment D - drift B b := by
  let C := b.cell.take B.carrier B.measurable
  let K := (keep B b).cell
  have hd : Disjoint K.carrier C.carrier :=
    disjoint_left.mpr fun _ hk hc => hk.2 hc.2
  have hu : b.cell.carrier = K.carrier ∪ C.carrier := by
    ext p
    change p ∈ b.cell.carrier ↔ (p ∈ b.cell.carrier ∧ p ∉ B.carrier) ∨
      (p ∈ b.cell.carrier ∧ p ∈ B.carrier)
    tauto
  have hq : P[|absent D B] ≪ P := cond_absolutelyContinuous
  filter_upwards [ae_cond_mem (μ := P) (absent_meas D B),
    hq.ae_le (D.version C), hq.ae_le (D.split b.cell K C hd hu)] with ω hω hv he
  have hz : D.count C ω = 0 := by
    have h0 : D.N ω C.carrier = 0 :=
      measure_mono_null (show C.carrier ⊆ B.carrier from inter_subset_right) hω
    simpa [h0] using hv.symm
  change b.event.indicator (D.compensated b.cell) ω =
    b.event.indicator (D.compensated K) ω -
      b.event.indicator (fun _ => (intensity a).real C.carrier) ω
  by_cases hw : ω ∈ b.event
  · rw [indicator_of_mem hw,indicator_of_mem hw,indicator_of_mem hw,he,Pi.add_apply]
    simp [MarkedPRM.compensated,hz,sub_eq_add_neg]
  simp [hw]

/-- A finite predictable integral from the project's isometry. The retained sum
is read on the same sample, using precisely the original compensating intensity. -/
theorem simple_transfer (B : Window a) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (b : ι → Block a F) :
    ⇑(D.integralL2 (∑ i ∈ s, c i • (b i).inClosure P)) =ᵐ[P[|absent D B]]
      fun ω => (∑ i ∈ s, c i * (keep B (b i)).increment D ω) -
        ∑ i ∈ s, c i * drift B (b i) ω := by
  rw [D.integralL2_sum]
  have hq : P[|absent D B] ≪ P := cond_absolutelyContinuous
  have term (i : ι) : ⇑(c i • (b i).incrementClass D) =ᵐ[P[|absent D B]]
      fun ω => c i * (keep B (b i)).increment D ω - c i * drift B (b i) ω := by
    filter_upwards [hq.ae_le (Lp.coeFn_smul (c i) ((b i).incrementClass D)),
      hq.ae_le ((b i).increment_memLp D).coeFn_toLp, block_transfer D B (b i)] with ω hs he hk
    rw [hs,Pi.smul_apply]
    change c i * ((b i).increment_memLp D).toLp ((b i).increment D) ω = _
    rw [he,hk,Pi.sub_apply,mul_sub]
  refine ((Lp.coeFn_finsetSum s (fun i => c i • (b i).incrementClass D)).filter_mono
    hq.ae_le).trans ?_
  refine (eventuallyEq_sum (s := s) (fun i _ => term i)).trans ?_
  exact Eventually.of_forall fun ω => by simp [Finset.sum_sub_distrib]

end Unified.Theory10
#print axioms Unified.Theory10.block_transfer
#print axioms Unified.Theory10.simple_transfer

namespace Unified.Theory10
open Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}

/-- Original-law limits and conditional-law limits may be taken in probability.
No joint pointwise choice of stochastic integrals is necessary. -/
theorem transfer_limits {H : Type*} [NormedAddCommGroup H] (hq : Q ≪ P)
    {X Y Z : ℕ → Ω → H} {x y z : Ω → H}
    (hx : TendstoInMeasure P X atTop x) (hy : TendstoInMeasure Q Y atTop y)
    (hz : TendstoInMeasure Q Z atTop z) (he : ∀ n, X n =ᵐ[Q] Y n - Z n) :
    x =ᵐ[Q] y - z := by
  obtain ⟨i,hi,ha⟩ := hx.exists_seq_tendsto_ae
  obtain ⟨j,hj,hb⟩ := (hy.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,hc⟩ := (hz.comp (hi.comp hj).tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hq.ae_le ha,hb,hc,ae_all_iff.mpr he] with ω h1 h2 h3 h4
  have hlim : Tendsto (fun n => X (i (j (k n))) ω) atTop (𝓝 (x ω)) :=
    h1.comp (hj.comp hk).tendsto_atTop
  apply tendsto_nhds_unique hlim
  exact ((h2.comp hk.tendsto_atTop).sub h3).congr' (Eventually.of_forall fun n =>
    (h4 (i (j (k n)))).symm)

end Unified.Theory10
#print axioms Unified.Theory10.transfer_limits

namespace Unified.Theory10
open Unified.Stable Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

theorem conditional_profile_integral {ι : Type*} (B : Window a) (r : ℝ≥0)
    (A : ι → Window a) (hf : ∀ i, ∀ p ∈ (A i).carrier, r < p.1)
    (hd : ∀ i, Disjoint B.carrier (A i).carrier)
    {S : Set Ω} (hs : MeasurableSet[F r] S) {f : (ι → ℕ) → ℝ} (hm : Measurable f) :
    (∫ ω in S, f (profile D.count A ω) ∂P[|absent D B]) =
      (P[|absent D B]).real S * ∫ ω, f (profile D.count A ω) ∂P := by
  let Q := P[|absent D B]
  let X := profile D.count A
  have hx : Measurable X := measurable_pi_iff.mpr fun _ => D.measurable _
  have he : (Q.restrict S).map X = Q S • P.map X := by
    ext V hv
    rw [smul_apply, smul_eq_mul, Measure.map_apply hx hv, Measure.map_apply hx hv,
      Measure.restrict_apply (hx hv),inter_comm]
    exact retained D B r A hf hd hs hv
  change (∫ ω, f (X ω) ∂Q.restrict S) = (Q S).toReal * ∫ ω, f (X ω) ∂P
  rw [← integral_map (μ := Q.restrict S) hx.aemeasurable hm.aestronglyMeasurable,
    he,integral_smul_measure,smul_eq_mul,integral_map hx.aemeasurable hm.aestronglyMeasurable]

/-- Conditional covariance on overlapping retained cells, tested on an arbitrary
past event. The multiplier is the conditional probability of that event. -/
theorem conditional_covariance (B : Window a) (r : ℝ≥0) (A C : Window a)
    (ha : ∀ p ∈ A.carrier, r < p.1) (hc : ∀ p ∈ C.carrier, r < p.1)
    (hba : Disjoint B.carrier A.carrier) (hbc : Disjoint B.carrier C.carrier)
    {S : Set Ω} (hs : MeasurableSet[F r] S) :
    (∫ ω in S, D.compensated A ω * D.compensated C ω ∂P[|absent D B]) =
      (P[|absent D B]).real S * (intensity a).real (A.carrier ∩ C.carrier) := by
  let Z : Fin 2 → Window a := ![A,C]
  let f := fun x : Fin 2 → ℕ =>
    ((x 0 : ℝ) - (intensity a).real A.carrier) * ((x 1 : ℝ) - (intensity a).real C.carrier)
  have hf : ∀ i, ∀ p ∈ (Z i).carrier, r < p.1 := by
    intro i
    fin_cases i
    · exact ha
    · exact hc
  have hd : ∀ i, Disjoint B.carrier (Z i).carrier := by
    intro i
    fin_cases i
    · exact hba
    · exact hbc
  rw [← D.covariance A C]
  exact conditional_profile_integral D B r Z hf hd hs (f := f) Measurable.of_discrete

end Unified.Theory10
#print axioms Unified.Theory10.conditional_covariance
