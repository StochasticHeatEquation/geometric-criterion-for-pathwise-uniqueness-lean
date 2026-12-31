import Unified.RenewPaths

/-! Finite representatives of almost surely finite stopping times preserve
the stopped σ-algebra and its deterministic translates under completeness. -/
open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Unified.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ σ : Ω → WithTop ℝ≥0}

/-- Replace infinity by zero without changing any finite reading. -/
def finiteVersion (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 := (τ ω).untopD 0

theorem finiteVersion_ae (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    (fun ω => (finiteVersion τ ω : WithTop ℝ≥0)) =ᵐ[P] τ := by
  filter_upwards [hf] with ω hw
  unfold finiteVersion
  cases he : τ ω with
  | top => exact (hw he).elim
  | coe t => rfl

theorem finiteVersion_add_ae (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (s : ℝ≥0) :
    (fun ω => ((finiteVersion τ ω + s : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P] (fun ω => τ ω + s) := by
  filter_upwards [finiteVersion_ae hf] with ω he
  exact (WithTop.coe_add ..).trans (congrArg (· + (s : WithTop ℝ≥0)) he)

variable [F.IsComplete P]

theorem stoppedSpace_congr (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (he : τ =ᵐ[P] σ) : hτ.measurableSpace = hσ.measurableSpace := by
  have le {τ σ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ) (hs : IsStoppingTime F σ)
      (h : τ =ᵐ[P] σ) : ht.measurableSpace ≤ hs.measurableSpace := by
    intro A ha
    obtain ⟨hm,hA⟩ := (ht.measurableSet A).mp ha
    refine (hs.measurableSet A).mpr ⟨hm, fun t => ?_⟩
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hA t)
    filter_upwards [h] with ω hw
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,hw]
  exact le_antisymm (le hτ hσ he) (le hσ hτ he.symm)

variable (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
include hτ hf

theorem finiteVersion_stop :
    IsStoppingTime F (fun ω => (finiteVersion τ ω : WithTop ℝ≥0)) :=
  hτ.congr_ae (finiteVersion_ae hf)

theorem finiteVersion_space :
    hτ.measurableSpace = (finiteVersion_stop hτ hf).measurableSpace :=
  stoppedSpace_congr _ _ (finiteVersion_ae hf).symm

theorem finiteVersion_add_stop (s : ℝ≥0) :
    IsStoppingTime F (fun ω => τ ω + s) :=
  (stopping (finiteVersion_stop hτ hf) s).congr_ae (finiteVersion_add_ae hf s).symm

theorem finiteVersion_add_space (s : ℝ≥0) :
    (finiteVersion_add_stop hτ hf s).measurableSpace =
      filtration (finiteVersion_stop hτ hf) s :=
  stoppedSpace_congr _ (stopping (finiteVersion_stop hτ hf) s) (finiteVersion_add_ae hf s).symm

end Unified.Shift
#print axioms Unified.Shift.finiteVersion_ae
#print axioms Unified.Shift.finiteVersion_stop
#print axioms Unified.Shift.finiteVersion_space
#print axioms Unified.Shift.finiteVersion_add_stop
#print axioms Unified.Shift.finiteVersion_add_space
