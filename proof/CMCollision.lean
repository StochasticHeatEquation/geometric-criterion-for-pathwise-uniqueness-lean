import CMShotCond

/-! The cost for a window with at least two points is controlled
by the second factorial moment, exactly lambda squared. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified.Theory09
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {h s t : ℝ≥0} {B : Window a}
    {f : Ω × Point → ℝ}

def collision (B : Window a) (ω : Ω) :=
  (D.count B ω : ℝ)^2 - D.count B ω

theorem collide_int (B : Window a) :
    Integrable (collision D B) P ∧
    (∫ ω, collision D B ω ∂P) = ((intensity a).real B.carrier)^2 := by
  obtain ⟨hx,h₁,h₂⟩ := D.count_moments B
  have hu := hx.integrable one_le_two
  have hv := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp hx
  refine ⟨hv.sub hu,?_⟩
  unfold collision
  rw [integral_sub hv hu,h₁,h₂,add_sub_cancel_right]

theorem collide_cond (hs : ∀ p ∈ B.carrier, s < p.1) :
    P[collision D B | F s] =ᵐ[P] fun _ => ((intensity a).real B.carrier)^2 := by
  have hle : futureCounts D.count s ≤ m := iSup_le fun A => (D.measurable A.val).comap_le
  have hm : Measurable[futureCounts D.count s] (D.count B) :=
    Measurable.of_comap_le
      (le_iSup (fun A : {A : Window a // ∀ p ∈ A.carrier, s < p.1} =>
        MeasurableSpace.comap (D.count A.val) inferInstance) ⟨B,hs⟩)
  have mg : Measurable[futureCounts D.count s] (collision D B) :=
    (show Measurable (fun n : ℕ => (n:ℝ)^2-n) from Measurable.of_discrete).comp hm
  have e := condExp_indep_eq hle (F.le s) mg.stronglyMeasurable (D.future s).symm
  rw [(collide_int D B).2] at e
  exact e

theorem count_collision (n : ℕ) (h : 1 < n) : (n:ℝ) ≤ (n:ℝ)^2 - n := by
  have h1 : (2:ℝ) ≤ n := by exact_mod_cast h
  nlinarith

end DotCM.Gate
#check @DotCM.Gate.collide_int
#print axioms DotCM.Gate.collide_int
#check @DotCM.Gate.collide_cond
#print axioms DotCM.Gate.collide_cond
#check @DotCM.Gate.count_collision
#print axioms DotCM.Gate.count_collision
