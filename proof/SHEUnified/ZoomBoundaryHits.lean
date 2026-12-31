import SHEUnified.ZoomHitLower
import SHEUnified.ZoomHitUpper

/-! v8 zoom-boundary-hits. Here lateBox L is the set of finite measures
with Y ≤ L and 1/L ≤ Z. H is the real probability of unitMany. The
density interpretation for each original solution is in ZoomHitEvent. -/
open MeasureTheory ProbabilityTheory Set SheTheorem Unified Unified.Local17.Physical
open scoped NNReal ENNReal

namespace SHEUnified.ZoomHits
universe v

theorem zoom_boundary_hits {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) :
    (∀ m : ℕ, @MeasurableSet FM (borel FM) (unitMany m) ∧
      @Measurable FM ℝ (borel FM) inferInstance (H K m)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ μ : FM,
      H K 1 μ ≤ C * (moment μ 128 ^ (1/4:ℝ) * (1 + moment μ 1) ^ (-8:ℝ))) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ L : ℝ, 0 < L → (lateBox L).Nonempty →
      0 < sInf (H K m '' lateBox L) ∧
      0 < ⨅ μ : ↥(lateBox L), H K m μ.val := by
  obtain ⟨C,hC,upper⟩ := actual_upper actual
  refine ⟨hit_borel K,⟨C,hC,fun μ => (upper μ).2⟩,?_⟩
  intro m hm L hl ne
  obtain ⟨_,hd,_,inf,inf'⟩ := many_lower actual m hm L hl ne
  exact ⟨hd.trans_le inf,hd.trans_le inf'⟩

/-- The law and upper constant are chosen before the starting measure.
Any other actual law for these powers agrees, including across universes. -/
theorem zoom_boundary_hits_power {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1 / α ≤ γ ∧ γ < 1) :
    ∃ K : Law, actualLaw.{0} K α γ ∧
      (∀ J : Law, actualLaw.{v} J α γ → J = K) ∧
      (∀ m : ℕ, @Measurable FM ℝ (borel FM) inferInstance (H K m)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ μ : FM,
        H K 1 μ ≤ C * (moment μ 128 ^ (1/4:ℝ) * (1 + moment μ 1) ^ (-8:ℝ))) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ L : ℝ, 0 < L → (lateBox L).Nonempty →
        0 < sInf (H K m '' lateBox L) := by
  obtain ⟨K,hK,_⟩ := ZoomAccess.zoom_access_power.{0} ha hg
  obtain ⟨borelH,upper,lower⟩ := zoom_boundary_hits.{0} hK
  exact ⟨K,hK,fun _ hJ => ZoomAccess.actual_same.{v,0} hJ hK,
    fun m => (borelH m).2,upper,fun m hm L hl ne => (lower m hm L hl ne).1⟩

section
universe w
variable {Ω : Type v} [s : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 s} [F.IsRightContinuous] [F.IsComplete P]
    {K : Law} {μ : FM} {γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

/-- The original solution may live on a different stochastic basis from
the one witnessing existence for the common law. -/
theorem white_solution_counts {W : WhiteNoise P F}
    (actual : actualLaw.{w} K 2 γ) (sol : Gaussian.Solution W γ μ X u) :
    ∃ f : Ω → ℝ → ℝ≥0, (∀ x, Measurable fun ω => f ω x) ∧
      (∀ᵐ ω ∂P, Continuous (f ω) ∧ (X 1 ω : Measure ℝ) = Paths.densityMeasure (f ω)) ∧
      ∀ m, P.real {ω | distinctHits m (f ω)} = H K m μ := by
  obtain ⟨f,mf,reg⟩ := sol.paths.fixed 1 one_pos
  have eq := ZoomAccess.actual_same.{w,0} actual (white_actual_zero_universe sol.admissible)
  rw [eq, Theory15.white_universe.{0,v} sol.admissible]
  exact ⟨f,mf,reg,white_probability sol f reg⟩

theorem jump_solution_counts {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (actual : actualLaw.{w} K a.val γ) (sol : Stable.LocalSolution D γ μ X u) :
    ∃ f : Ω → ℝ → ℝ≥0, (∀ x, Measurable fun ω => f ω x) ∧
      (∀ᵐ ω ∂P, Continuous (f ω) ∧ (X 1 ω : Measure ℝ) = Paths.densityMeasure (f ω)) ∧
      ∀ m, P.real {ω | distinctHits m (f ω)} = H K m μ := by
  obtain ⟨f,mf,reg⟩ := sol.paths.fixed 1 one_pos
  have eq := ZoomAccess.actual_same.{w,0} actual
    (jump_actual_zero_universe (a := a) sol.admissible)
  rw [eq, Theory15.jump_universe.{0,v} (b := a) sol.admissible]
  exact ⟨f,mf,reg,jump_probability sol f reg⟩

end

end SHEUnified.ZoomHits
