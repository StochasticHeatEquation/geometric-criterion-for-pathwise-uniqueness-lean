import SHEUnified.R2B.TerminalMeasureLimit
import Mathlib.Probability.Kernel.Defs
import Mathlib.Topology.Metrizable.Basic

/-! fixed-coefficient-borel-laws, measure-theoretic part.
The state includes zero mass. Trajectories have the trace of the evaluation
sigma field. No topology on the trajectory space is used in the proof. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal
namespace G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

abbrev State := FiniteMeasure ℝ
abbrev Path := {x : ℝ≥0 → State // IsCadlag x}
abbrev Joint (D : Type*) := Path × D
abbrev Positive := {t : ℝ≥0 // 0 < t}
abbrev Block (D : Type*) (s : Finset Positive) := (s → State) × D

variable {D : Type*} [MeasurableSpace D]

def initial (x : Joint D) := x.1.val 0
def read (s : Finset Positive) (x : Joint D) : Block D s :=
  (fun i => x.1.val i.val.val,x.2)

theorem initial_meas : Measurable (initial (D := D)) :=
  (measurable_pi_apply _).comp (measurable_subtypeVal.comp measurable_fst)

theorem read_meas (s : Finset Positive) : Measurable (read (D := D) s) :=
  (measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply i.val.val).comp
      (measurable_subtypeVal.comp measurable_fst))).prodMk measurable_snd

def project {s t : Finset Positive} (h : s ⊆ t) (x : Block D t) : Block D s :=
  (fun i => x.1 ⟨i.val,h i.property⟩,x.2)

theorem project_meas {s t : Finset Positive} (h : s ⊆ t) :
    Measurable (project (D := D) h) :=
  (measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply (⟨i.val,h i.property⟩ : t)).comp measurable_fst)).prodMk measurable_snd

def cylinders (D : Type*) [MeasurableSpace D] : Set (Set (Joint D)) :=
  {C | ∃ (A : Set State), MeasurableSet A ∧ ∃ (s : Finset Positive) (B : Set (Block D s)),
    MeasurableSet B ∧ C = initial ⁻¹' A ∩ read s ⁻¹' B}

theorem cylinders_pi : IsPiSystem (cylinders D) := by
  classical
  rintro _ ⟨A,ha,s,B,hb,rfl⟩ _ ⟨U,hu,t,V,hv,rfl⟩ _
  have hs : s ⊆ s ∪ t := Finset.subset_union_left
  have ht : t ⊆ s ∪ t := Finset.subset_union_right
  refine ⟨A ∩ U,ha.inter hu,s ∪ t,project hs ⁻¹' B ∩ project ht ⁻¹' V,
    (project_meas hs hb).inter (project_meas ht hv),?_⟩
  ext x
  change ((initial x ∈ A ∧ read s x ∈ B) ∧ (initial x ∈ U ∧ read t x ∈ V)) ↔
    ((initial x ∈ A ∧ initial x ∈ U) ∧ (read s x ∈ B ∧ read t x ∈ V))
  exact and_and_and_comm

/-- Every time is allowed, not just times in a single preselected list. -/
theorem cylinders_generate : (inferInstance : MeasurableSpace (Joint D)) =
    MeasurableSpace.generateFrom (cylinders D) := by
  classical
  apply le_antisymm
  · let canonical : MeasurableSpace (Joint D) := inferInstance
    let g := MeasurableSpace.generateFrom (cylinders D)
    have hpath (t : ℝ≥0) : Measurable[g] (fun x : Joint D => x.1.val t) := by
      intro A ha
      apply MeasurableSpace.measurableSet_generateFrom
      rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
      · subst t
        exact ⟨A,ha,∅,univ,MeasurableSet.univ,by rw [preimage_univ,inter_univ]; rfl⟩
      let i : Positive := ⟨t,ht⟩
      let s : Finset Positive := {i}
      let j : s := ⟨i,Finset.mem_singleton_self _⟩
      let f : Block D s → State := fun z => z.1 j
      have hf : Measurable f := (measurable_pi_apply j).comp measurable_fst
      refine ⟨univ,MeasurableSet.univ,s,f ⁻¹' A,hf ha,?_⟩
      rw [preimage_univ,univ_inter]
      rfl
    have hnoise : Measurable[g] (fun x : Joint D => x.2) := by
      intro U hu
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨univ,MeasurableSet.univ,∅,Prod.snd ⁻¹' U,measurable_snd hu,?_⟩
      rw [preimage_univ,univ_inter]
      rfl
    have h : @Measurable (Joint D) (Joint D) g canonical id :=
      ((measurable_pi_iff.mpr hpath).subtype_mk (h := fun x => x.1.property)).prodMk hnoise
    exact fun _ hC => h hC
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A,ha,s,B,hb,rfl⟩
    exact (initial_meas ha).inter (read_meas s hb)

variable [TopologicalSpace D] [BorelSpace D] [SecondCountableTopology D]

/-- Only the one-start, fixed-coefficient projection of regularization-limit.
It says nothing about kernels, Borel dependence, or the uniqueness of a
subsequential law. Each n can be realized on a different probability space. -/
def FixedLimit (sol : State → ProbabilityMeasure (Joint D) → Prop) : Prop :=
  ∀ (μ : State) (μn : ℕ → State), Tendsto μn atTop (𝓝 μ) →
    ∀ L : ℕ → ProbabilityMeasure (Joint D), (∀ n, sol (μn n) (L n)) →
    ∀ s : Finset Positive, ∃ (φ : ℕ → ℕ) (R : ProbabilityMeasure (Joint D)),
      StrictMono φ ∧ sol μ R ∧
      Tendsto (fun k => (L (φ k)).map (read s)) atTop (𝓝 (R.map (read s)))

variable {sol : State → ProbabilityMeasure (Joint D) → Prop}
    {Q : State → ProbabilityMeasure (Joint D)}

theorem continuous_blocks (limit : FixedLimit sol) (existsQ : ∀ μ, sol μ (Q μ))
    (unique : ∀ μ R, sol μ R → R = Q μ) (s : Finset Positive) :
    Continuous (fun μ => (Q μ).map (read s)) := by
  apply continuous_iff_seqContinuous.mpr
  intro μn μ h
  apply tendsto_of_subseq_tendsto
  intro n hn
  obtain ⟨φ,R,_,hR,hφ⟩ :=
    limit μ (μn ∘ n) (h.comp hn) (fun k => Q (μn (n k))) (fun k => existsQ _) s
  rw [unique μ R hR] at hφ
  exact ⟨φ,hφ⟩

/-- A continuous family of weak laws is a measurable family of measures.
We use decreasing continuous approximations for closed sets. -/
theorem measurable_weak_family {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] {L : State → ProbabilityMeasure X}
    (hc : Continuous L) : Measurable (fun μ => (L μ : Measure X)) := by
  have closed (s : Set X) (hs : IsClosed s) : Measurable fun μ => (L μ : Measure X) s := by
    apply measurable_of_tendsto_metrizable
      (f := fun n μ => ∫⁻ x, (hs.apprSeq n x : ℝ≥0∞) ∂(L μ))
    · exact fun n => ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
        (hs.apprSeq n)).comp hc).measurable
    · exact tendsto_pi_nhds.mpr fun μ =>
        HasOuterApproxClosed.tendsto_lintegral_apprSeq hs (L μ).toMeasure
  exact Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (by rw [BorelSpace.measurable_eq (α := X),borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed closed

variable [PseudoMetrizableSpace D]

def IsKernel (Q : State → ProbabilityMeasure (Joint D)) : Prop :=
  Measurable (fun μ => (Q μ : Measure (Joint D))) ∧
    ∃ K : Kernel State (Joint D), IsMarkovKernel K ∧ ∀ μ, K μ = (Q μ : Measure (Joint D))

theorem kernel_of_limit (limit : FixedLimit sol) (existsQ : ∀ μ, sol μ (Q μ))
    (unique : ∀ μ R, sol μ R → R = Q μ)
    (start : ∀ μ, ∀ᵐ x ∂(Q μ : Measure (Joint D)), initial x = μ) : IsKernel Q := by
  classical
  have hm : Measurable (fun μ => (Q μ : Measure (Joint D))) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure cylinders_generate cylinders_pi
    rintro _ ⟨A,ha,s,B,hb,rfl⟩
    have hB := (Measure.measurable_coe hb).comp
      (measurable_weak_family (continuous_blocks limit existsQ unique s))
    have e : (fun μ => (Q μ : Measure (Joint D)) (initial ⁻¹' A ∩ read s ⁻¹' B)) =
        A.indicator (fun μ => ((Q μ).map (read s) : Measure (Block D s)) B) := by
      funext μ
      by_cases h : μ ∈ A
      · rw [indicator_of_mem h,ProbabilityMeasure.map_apply' _ (read_meas s).aemeasurable hb]
        apply measure_congr
        filter_upwards [start μ] with x hx
        exact and_iff_right (show initial x ∈ A from hx.symm ▸ h)
      · rw [indicator_of_notMem h,← measure_empty (μ := (Q μ : Measure (Joint D)))]
        apply measure_congr
        filter_upwards [start μ] with x hx
        change (initial x ∈ A ∧ read s x ∈ B) ↔ False
        rw [hx]
        simp [h]
    rw [e]
    exact hB.indicator ha
  let K : Kernel State (Joint D) := ⟨fun μ => (Q μ : Measure (Joint D)),hm⟩
  exact ⟨hm,K,⟨fun μ => inferInstanceAs (IsProbabilityMeasure (Q μ : Measure (Joint D)))⟩,
    fun _ => rfl⟩

end G23.JointLaw
