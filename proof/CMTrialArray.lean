import CMTrialProbability
import CMStableInput

/-! Probability on the canonical marked array, with the actual
conditional field F s. This is the probability of an available
upward edit, before imposing the solution tests. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {α : Index}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z)
open DotCM.Mix (restore restore_mass restored_raw restore_focus sourceDiagnostics
  read_source outputBound originalZoom originalZoom_time)

open Unified.Local17.Zoom.Jump (markUnit)
variable {γ : ℝ} {b : Strong.Fixed α.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ} {s : ℝ≥0} {x c : ℝ}

omit [F.IsRightContinuous] [IsProbabilityMeasure ρ] in
theorem trial_array (μ : Strong.State) {hh : 0 < h} {hc : 1 < c} {L : Set MarkedData}
    {T : MarkedData → MarkedData} (p : Prepared N ρ r μ w s hh x hc L T) :
    0 < chance α c ∧ P[ticket N L | F s] =ᵐ[P] (fun _ => chance α c) := by
  have he : ticket N L =ᵐ[P] trial N s hh x hc := by
    filter_upwards [p.low_exact] with ω hω
    by_cases hm : fullArray N .all ω ∈ L
    · simp [trial,ticket,hm,hω.mp hm]
    · simp [trial,ticket,hm,mt hω.mpr hm]
  exact ⟨chance_pos α hc,(condExp_congr_ae he).trans (trial_conditional N s hh x hc)⟩

theorem actual_edit_opportunity (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mw : Measurable[markPast N s] w) :
    ∃ L T, Prepared N ρ r μ w s hh x hc L T ∧
      0 < chance α c ∧
      P[ticket N L | F s] =ᵐ[P] (fun _ => chance α c) ∧
      (∀ᵐ ω ∂P, (∃! p, first (actualBand α s hh x hc) p (N.N ω)) ↔
        N.count (actualBand α s hh x hc) ω ≠ 0) ∧
      ∃ g : Measure Point → MarkedData, Measurable g ∧ fullArray N .all =ᵐ[P] g ∘ N.N ∧
      ∀ᵐ ω ∂P, fullArray N .all ω ∈ L →
        ∃ q : Point, first (actualBand α s hh x hc) q (N.N ω) ∧
          rank α c (q.2.2 / markUnit α h) < 1/2 ∧
          let z := unrank α c (rank α c (q.2.2 / markUnit α h) + 1/2)
          q.2.2 / markUnit α h < z ∧ z ∈ Icc 1 c ∧
          let J := rest (actualBand α s hh x hc) (N.N ω)
          N.N ω = J + Measure.dirac q ∧
          T (fullArray N .all ω) = g (J + Measure.dirac (q.1,q.2.1,markUnit α h * z)) := by
  obtain ⟨L,T,p⟩ := stable_input N ha hr μ s hh x hc mw
  obtain ⟨hp,he⟩ := trial_array N μ p
  exact ⟨L,T,p,hp,he,first_physical N s hh x hc,success_edit N μ p⟩

end DotCM.Gate
#check @DotCM.Gate.trial_array
#print axioms DotCM.Gate.trial_array
#check @DotCM.Gate.actual_edit_opportunity
#print axioms DotCM.Gate.actual_edit_opportunity
