import Unified.Theory14.SourceSites

/-! The transform factorization adapts Actual.SeparateCloud at 0fab9adc.
The finite-read argument adapts Geometry.BlockIndep at 24c8b2aa.
We retain actual measure evaluations, including arbitrary infinite windows. -/
open Filter Set MeasureTheory Unified.Stable ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Unified.Theory14.Source

variable {δ : Measure Point}
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Patch δ) (w : ι → ℝ) (B : κ → Patch δ) (d : κ → ℝ)

theorem probe_union (z : Point) :
    probe (Sum.elim A B) (Sum.elim w d) z = probe A w z + probe B d z := by
  simp [probe,Fintype.sum_sum_type]

theorem testCount_union (ω : Cloud) :
    testCount (Sum.elim A B) (Sum.elim w d) ω = testCount A w ω + testCount B d ω := by
  simp [testCount,Fintype.sum_sum_type]

theorem cumulant_split (h : ∀ i j, Disjoint (A i).carrier (B j).carrier) :
    cumulant δ (probe (Sum.elim A B) (Sum.elim w d)) =
      cumulant δ (probe A w) + cumulant δ (probe B d) := by
  unfold cumulant
  rw [← integral_add (probe_int A w) (probe_int B d)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [probe_union]
  by_cases hz : ∃ i, z ∈ (A i).carrier
  · obtain ⟨i,hi⟩ := hz
    have hn (j) : z ∉ (B j).carrier := disjoint_left.mp (h i j) hi
    simp [probe_zero B d hn,wave_zero]
  · push Not at hz
    simp [probe_zero A w hz,wave_zero]

variable [SigmaFinite δ]

theorem twin_transform (h : ∀ i j, Disjoint (A i).carrier (B j).carrier) :
    (∫ ω, wave (testCount A w ω + testCount B d ω) ∂cloudLaw δ) =
      Complex.exp (cumulant δ (probe A w)) *
        Complex.exp (cumulant δ (probe B d)) := by
  simp_rw [← testCount_union]
  rw [cloud_transform,cumulant_split _ _ _ _ h,Complex.exp_add]

theorem separate_vectors (h : ∀ i j, Disjoint (A i).carrier (B j).carrier) :
    IndepFun (readCloud A) (readCloud B) (cloudLaw δ) := by
  apply (indepFun_iff_charFunDual_prod (read_meas A).aemeasurable (read_meas B).aemeasurable).2
  intro L
  let U := L.comp (ContinuousLinearMap.inl ℝ (ι → ℝ) (κ → ℝ))
  let V := L.comp (ContinuousLinearMap.inr ℝ (ι → ℝ) (κ → ℝ))
  have he (ω : Cloud) : L (readCloud A ω,readCloud B ω) =
      testCount A (weights U) ω + testCount B (weights V) ω := by
    rw [← linear_count A U,← linear_count B V]
    change _ = L (readCloud A ω,0) + L (0,readCloud B ω)
    simp [← map_add]
  rw [char_cloud A,char_cloud B,char_wave ((read_meas A).prodMk (read_meas B))]
  simp_rw [he]
  exact twin_transform A (weights U) B (weights V) h

section Reads
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I J : Type*}

@[instance_reducible]
def finiteReads (f : I → Ω → ℝ≥0∞) (s : Finset I) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun w (i : s) => f i w) inferInstance

omit m in
theorem readMono (f : I → Ω → ℝ≥0∞) : Monotone (finiteReads f) := by
  intro s t h
  let : MeasurableSpace Ω := finiteReads f t
  have a : Measurable[finiteReads f t] (fun w (i : t) => f i w) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_iff.mpr (fun i : s =>
    (measurable_pi_apply (⟨i.val,h i.property⟩ : t)).comp a)).comap_le

theorem readsIndependent {f : I → Ω → ℝ≥0∞} {g : J → Ω → ℝ≥0∞}
    (mf : ∀ i, Measurable (f i)) (mg : ∀ j, Measurable (g j))
    (ind : ∀ (s : Finset I) (t : Finset J),
      IndepFun (fun w (i : s) => f i w) (fun w (j : t) => g j w) P) :
    Indep (⨆ s, finiteReads f s) (⨆ t, finiteReads g t) P := by
  classical
  have a (s : Finset I) : finiteReads f s ≤ m :=
    (measurable_pi_iff.mpr (fun i : s => mf i)).comap_le
  have b (t : Finset J) : finiteReads g t ≤ m :=
    (measurable_pi_iff.mpr (fun j : t => mg j)).comap_le
  refine indep_iSup_of_monotone (fun s => ?_) a (iSup_le b) (readMono f)
  exact (indep_iSup_of_monotone (fun t => (ind s t).symm) b (a s) (readMono g)).symm

end Reads
end Unified.Theory14.Source
