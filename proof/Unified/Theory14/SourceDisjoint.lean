import Unified.Theory14.SourceTransform

/-! Adapted from Actual DisjointCloud at
0fab9adc54a82d28d8ccf9f74da9679beb8f42db. The intensity here is an
arbitrary sigma-finite measure on the original three coordinates. -/
open Filter Set MeasureTheory Unified.Stable ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Unified.Theory14.Source

variable {δ : Measure Point}
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Patch δ) (w : ι → ℝ)

theorem cumulant_disjoint (h : Pairwise fun i j => Disjoint (A i).carrier (A j).carrier) :
    cumulant δ (probe A w) =
      ∑ i, cumulant δ ((A i).carrier.indicator (fun _ => w i)) := by
  have hi (i : ι) : Integrable
      (fun z => wave ((A i).carrier.indicator (fun _ => w i) z) - 1) δ := by
    rw [← probe_single (A i) (w i)]
    exact probe_int _ _
  unfold cumulant
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  by_cases hz : ∃ i, z ∈ (A i).carrier
  · obtain ⟨i,hi⟩ := hz
    have hn (j : ι) (_ : j ∈ Finset.univ) (hj : j ≠ i) : z ∉ (A j).carrier :=
      fun hz => disjoint_left.mp (h hj) hz hi
    rw [probe, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j h' hj =>
      indicator_of_notMem (hn j h' hj) _), Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    exact fun j h' hj => by rw [indicator_of_notMem (hn j h' hj),wave_zero,sub_self]
  · push Not at hz
    rw [probe_zero A w hz,wave_zero,sub_self]
    exact (Finset.sum_eq_zero fun i _ => by rw [indicator_of_notMem (hz i),wave_zero,sub_self]).symm

def readCloud (ω : Cloud) (i : ι) : ℝ := tally (A i) ω
theorem real_tally_meas (D : Patch δ) : Measurable (fun ω => (tally D ω : ℝ)) :=
  (measurable_of_countable _).comp (tally_meas D)
omit [Fintype ι] in
theorem read_meas : Measurable (readCloud A) :=
  Measurable.of_eval fun i => real_tally_meas (A i)

variable [SigmaFinite δ]

theorem char_wave {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] {X : Cloud → E} (h : Measurable X) (L : StrongDual ℝ E) :
    charFunDual ((cloudLaw δ).map X) L = ∫ ω, wave (L (X ω)) ∂cloudLaw δ := by
  rw [charFunDual_apply,integral_map h.aemeasurable (by fun_prop)]
  rfl

def weights (L : StrongDual ℝ (ι → ℝ)) (i : ι) := L (Pi.basisFun ℝ ι i)

omit [SigmaFinite δ] in
theorem linear_count (L : StrongDual ℝ (ι → ℝ)) (ω : Cloud) :
    L (readCloud A ω) = testCount A (weights L) ω := by
  let b := Pi.basisFun ℝ ι
  calc
    _ = L (∑ i, (readCloud A ω i) • b i) := by
      rw [show (∑ i, readCloud A ω i • b i) = readCloud A ω by simpa [b] using b.sum_repr (readCloud A ω)]
    _ = _ := by simp [map_sum,mul_comm,testCount,weights,readCloud,b]

theorem char_cloud (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual ((cloudLaw δ).map (readCloud A)) L =
      Complex.exp (cumulant δ (probe A (weights L))) := by
  rw [char_wave (read_meas A)]
  simp_rw [linear_count A L]
  exact cloud_transform _ _

theorem one_coordinate [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) (i : ι) (x : ℝ) :
    (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) x = weights L i * x := by
  have e : Pi.single (M:=fun _ : ι => ℝ) i x = x • Pi.basisFun ℝ ι i := by
    rw [Pi.basisFun_apply,← Pi.single_smul,smul_eq_mul,mul_one]
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,e,map_smul,
    smul_eq_mul,mul_comm]
  rfl

theorem cloud_independent_real (h : Pairwise fun i j => Disjoint (A i).carrier (A j).carrier) :
    iIndepFun (fun i ω => (tally (A i) ω : ℝ)) (cloudLaw δ) := by
  classical
  apply (iIndepFun_iff_charFunDual_pi (fun i => (real_tally_meas (A i)).aemeasurable)).2
  intro L
  change charFunDual ((cloudLaw δ).map (readCloud A)) L = _
  rw [char_cloud A L,cumulant_disjoint _ _ h,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [char_wave (real_tally_meas (A i))]
  simp_rw [one_coordinate L i]
  exact (tally_transform (A i) _).symm

theorem as_real : MeasurableEmbedding (fun n : ℕ => (n : ℝ)) :=
  ⟨Nat.cast_injective,measurable_of_countable _,fun _ _ => (Set.to_countable _).image _ |>.measurableSet⟩

theorem tally_independent (h : Pairwise fun i j => Disjoint (A i).carrier (A j).carrier) :
    iIndepFun (fun i => tally (A i)) (cloudLaw δ) := by
  have hi := (cloud_independent_real A h).comp (fun _ => as_real.invFun) (fun _ => as_real.measurable_invFun)
  have he (n : ℕ) : as_real.invFun (n:ℝ) = n := as_real.leftInverse_invFun n
  simpa only [Function.comp_def,he] using hi

end Unified.Theory14.Source
