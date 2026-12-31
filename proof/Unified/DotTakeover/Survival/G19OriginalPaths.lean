import Unified.DotTakeover.Survival.G19CGap
import Unified.Local17.OrderedHeat
import Unified.Local18.FocusVariation
import Actual.FullSolution
import Unified.DotTakeover.Survival.G19DiffRead

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X U Z : Paths.Process Ω} {x u z : Paths.Field Ω} {ν δ : FM} {α γ : ℝ}

/- Measurability of the actual difference follows from the split, including
when a version differs from canonical variation on a null set. -/
omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem original_difference_adapted (hx : Adapted F X) (hu : Adapted F U)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w) : Adapted F Z := by
  intro t
  have mv : Measurable[F t] (fun w => variation (X t w) (U t w)) :=
    @Local18.Focus.variationMeas Ω (F t) (X t) (U t) (hx t) (hu t)
  have ev : Z t =ᵐ[P] fun w => variation (X t w) (U t w) := by
    filter_upwards [split] with w hw
    have le : (U t w : Measure ℝ) ≤ (X t w : Measure ℝ) := by
      rw [hw t,FiniteMeasure.toMeasure_add]
      exact fun A => (show (U t w : Measure ℝ) A ≤
        (U t w : Measure ℝ) A + (Z t w : Measure ℝ) A from le_self_add)
    apply gap_cancel (ν := U t w)
    rw [← hw t,add_comm]
    symm
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add]
    exact variation_add_of_order le
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (mv hA)
  filter_upwards [ev] with w hw
  change Z t w ∈ A ↔ variation (X t w) (U t w) ∈ A
  rw [hw]

/- Replace only the density of the recovered difference. The processes,
the filtration and all null-set versions of the input remain unchanged. -/
omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem original_difference_paths
    (hx : Paths.PathData P F α (ν+δ) X x) (hu : Paths.PathData P F α ν U u)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w)
    (pz : Paths.PredictableField F.predictable z) (lz : Paths.RepresentsLeft P Z z) :
    Shift.RandomPaths P F α (fun _ => δ) Z z := by
  have hz := gap_path_data hx hu (original_difference_adapted hx.adapted hu.adapted split) split
  exact ⟨hz.adapted,hz.initial,hz.cadlag,hz.gaussian,pz,lz⟩

/-- Heat mean on every Borel set, with the deterministic measure at zero. -/
theorem original_difference_heat {i : Option Stable.Index}
    (hx : orderedWeak i γ P F (ν+δ) X) (hu : orderedWeak i γ P F ν U)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w) :
    ReadPaths P F Z δ ∧
    ∀ t : ℝ, 0 ≤ t → ∀ A : Set ℝ, MeasurableSet A →
      (∫ w, (Z t.toNNReal w).toMeasure.real A ∂P) =
        if t = 0 then δ.toMeasure.real A else Theory03.Forward.gapPair δ t A := by
  have tx := ordered_readings hx
  have tu := ordered_readings hu
  have hz := diff_paths tx tu (original_difference_adapted tx.1.ad tu.1.ad split) split
  refine ⟨hz,?_⟩
  intro t ht A hA
  rcases ht.eq_or_lt with e|pos
  · subst t
    rw [ite_eq_left rfl,Real.toNNReal_zero]
    have h0 {μ : FM} {Y : Paths.Process Ω} (s : orderedWeak i γ P F μ Y) :
        ∀ᵐ w ∂P, Y 0 w = μ := by
      cases i with
      | none =>
        obtain ⟨_,_,sol⟩ := s
        exact sol.paths.initial
      | some a =>
        obtain ⟨_,_,sol⟩ := s
        exact sol.paths.initial
    refine (integral_congr_ae (g := fun _ => δ.toMeasure.real A) ?_).trans (by simp)
    filter_upwards [h0 hx,h0 hu,split] with w ix iu h
    have he := h 0
    rw [ix,iu] at he
    rw [← gap_cancel he]
  rw [ite_eq_right pos.ne']
  have id := hz.1.mean 0 t le_rfl pos A hA univ MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at id
  refine id.symm.trans ((integral_congr_ae
    (g := fun _ => Theory03.Forward.gapPair δ t A) ?_).trans (by simp))
  filter_upwards [hz.1.seed t pos A] with w hw
  simpa only [heatAt,Real.toNNReal_zero,sub_zero] using hw

end SHEUnified.Group19
end

#check @SHEUnified.Group19.original_difference_adapted
#print axioms SHEUnified.Group19.original_difference_adapted
#check @SHEUnified.Group19.original_difference_paths
#print axioms SHEUnified.Group19.original_difference_paths
#check @SHEUnified.Group19.original_difference_heat
#print axioms SHEUnified.Group19.original_difference_heat
