import Unified.DotTakeover.DS5Detection

/-! Exact completed noise fields and the completed-standard-Borel
    specialization of the same-noise construction. -/
noncomputable section
universe v
open MeasureTheory Set Filter Unified Unified.Couple Unified.Stable SheTheorem
open scoped NNReal ENNReal
namespace DS5.Detection

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {γ : ℝ} {μ : FiniteMeasure ℝ}

def allCounts (D : MarkedPRM a P F) : MeasurableSpace Ω :=
  ⨆ B : {B : Set Point // MeasurableSet B},
    MeasurableSpace.comap (fun ω => D.N ω B.val) inferInstance

theorem full_count_input (D : MarkedPRM a P F) :
    jumpInput D = augment P (allCounts D) := by
  apply le_antisymm
  · refine sup_le (iSup_le fun A => ?_) (MeasurableSpace.generateFrom_le ?_)
    · have me : Measurable[allCounts D] (fun ω => D.N ω A.carrier) :=
        Measurable.of_comap_le (le_iSup (fun B : {B : Set Point // MeasurableSet B} =>
          MeasurableSpace.comap (fun ω => D.N ω B.val) inferInstance)
          ⟨A.carrier,A.measurable⟩)
      have hv : Measurable[augment P (allCounts D)]
          ((fun n : ℕ => (n:ℝ≥0∞)) ∘ D.count A) := by
        intro S hS
        refine ⟨_,me hS,?_⟩
        filter_upwards [D.version A] with ω hw
        simp only [mem_preimage,Function.comp_apply,hw]
      exact (((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).measurableEmbedding
        Nat.cast_injective).measurable_comp_iff.mp hv).comap_le
    · intro S hS
      refine ⟨∅,@MeasurableSet.empty _ (allCounts D),?_⟩
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with ω hw
      exact iff_of_false hw (notMem_empty _)
  · rw [jump_input_eq D]
    have le : allCounts D ≤ augment P (JumpBoxes.data D) :=
      iSup_le fun B => (JumpBoxes.meas_eval D B.property).comap_le
    rintro S ⟨B,hB,e⟩
    obtain ⟨A,hA,e'⟩ := le B hB
    exact ⟨A,hA,e.trans e'⟩

theorem full_white_input (W : WhiteNoise P F) :
    whiteInput W = augment P (MeasurableSpace.comap (whiteCode W) inferInstance) :=
  whiteInput_eq_augment W

theorem detect_all_counts [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {Z : Paths.Process Ω} {u : Paths.Field Ω}
    (h : LocalSolution D γ μ Z u) (gap : TestGap P (massTwo Z) (jumpCode D)) :
    detected P (augment P (allCounts D)) Z := by
  rw [← full_count_input D]
  exact detect_jump h gap

section Completion
variable [StandardBorelSpace Ω]
local instance completeProb (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure P.completion := ⟨show P Set.univ = 1 from measure_univ⟩

variable {G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))}
    [G.IsComplete P.completion] [G.IsRightContinuous]
    {Z : Paths.Process (NullMeasurableSpace Ω P)} {u : Paths.Field (NullMeasurableSpace Ω P)}

theorem white_completion {W : WhiteNoise P.completion G}
    (h : Gaussian.Solution W γ μ Z u)
    (gap : TestGap P.completion (massTwo Z) (whiteCode W)) :
    WhiteSeparation.{v} γ μ ∧ ¬ Gaussian.PathwiseUnique.{v} γ μ :=
  separate_white (core_completion P) h gap

theorem jump_completion {D : MarkedPRM a P.completion G}
    (h : LocalSolution D γ μ Z u)
    (gap : TestGap P.completion (massTwo Z) (jumpCode D)) :
    JumpSeparation.{v} a γ μ ∧ ¬ JumpPathwiseUnique.{v} a γ μ :=
  separate_jump (core_completion P) h gap
end Completion

#print axioms full_count_input
#print axioms full_white_input
#print axioms detect_all_counts
#print axioms white_completion
#print axioms jump_completion
end DS5.Detection
