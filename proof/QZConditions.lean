import QZAdjoint
import QZHits

/-! Original numerical return bound from the physical box adjoint.
The numerical space is small because this is the existence field of
the original law. The independent all-solutions estimate is unchanged. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ContDiff
namespace Unified.QuantZoom
open SHEClosed.Actual.Regularity
open DotTakeover.StoppedShapeUnified (PowerData alpha)
open Local17.Physical (Law powerIndex actualLaw)
open Theory14 (BoundarySolution)
open SHEUnified.Group12 (PaperWitness)
universe v
variable {K : Law} {α γ ρ : ℝ} {μ : FiniteMeasure ℝ}
    {H : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}
    {Ω : Type} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete Q]
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem actual_parameters (a : actualLaw.{v} K α γ) :
    1 < α ∧ α ≤ 2 ∧ 1/α ≤ γ ∧ γ < 1 := by
  rcases a with ⟨hg,rfl,_⟩ | ⟨δ,hg,rfl,_⟩
  · exact ⟨by norm_num,le_rfl,hg⟩
  exact ⟨δ.property.1,δ.property.2.le,hg⟩

theorem certificate_range (a : actualLaw.{v} K α γ) (hi : powerIndex α γ < 1) :
    1 ≤ α*γ ∧ α*γ < 3*(α-1)/2 := by
  obtain ⟨ha,_,hg,hu⟩ := actual_parameters a
  have p := zero_lt_one.trans ha
  have low := (div_le_iff₀ p).mp hg
  have d : 0 < α-α*γ := by nlinarith
  have e := (div_lt_iff₀ (by positivity : 0 < 2*(α-α*γ))).mp hi
  constructor <;> linarith

theorem actual_power (hm : μ ≠ 0) (sol : BoundarySolution Q F K α γ μ X u) :
    ∃ S : PowerData Q F γ μ X u, alpha S = α := by
  rcases sol with ⟨W,s,rfl,rfl⟩ | ⟨δ,N,s,rfl,rfl⟩
  · exact ⟨.gaussian W ((gaussian_iff hm).mpr s),rfl⟩
  exact ⟨.stable δ N ((stable_iff hm).mpr s).toSolution,rfl⟩


theorem bounds_of_one_solution (s : PaperWitness.{v} α γ K ρ H G) (hm : μ ≠ 0)
    (sol : BoundarySolution Q F K α γ μ X u)
    (given : ShapeInput α γ) :
    ReturnBounds (powerIndex α γ) ρ := by
  apply branches
  intro lo hi
  obtain ⟨ha,ht,_⟩ := actual_parameters s.1
  obtain ⟨hj,hj'⟩ := certificate_range s.1 hi
  have r : Regime α (α*γ) (powerIndex α γ) := ⟨ha,ht,hj,hj',rfl,lo,hi⟩
  obtain ⟨B,shape⟩ := given r
  obtain ⟨τ,lt,tu,sign⟩ := improve_exponent r shape
  obtain ⟨M,hM,bd⟩ := uniform_tests r B
  have p := (sol.data hm zero_lt_one).1.1
  obtain ⟨S,eq⟩ := actual_power hm sol
  have dr : DriftData Q X α (α*γ) (powerIndex α γ) τ B := by
    refine ⟨⟨M,hM,fun h hh y _ ν => bd h hh.1 y.2 ν⟩,?_⟩
    rintro φ hd ⟨d,hp,sub⟩ pos
    let a := min (d/2) 1
    have pa : 0 < a := lt_min (by positivity) zero_lt_one
    have ad : a < d := (min_le_left _ _).trans_lt (half_lt_self hp)
    have au : a < 2 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨D,hk,ht4,hv,box⟩ := fixed_original_exists r.par pa
      B.S B.J B.P₀ B.bB B.bF B.zeroJ hm S eq.symm rfl (r9_shape_sign r B sign)
      hd pos hp sub ad au
    have cut : tsupport φ ⊆ Icc a 2 :=
      fun z hz => ⟨ad.le.trans (sub hz).1,(sub hz).2⟩
    exact pair_of_r9 (test_of_box (r:=r) (B:=B) (D:=D) pa ⟨hk,ht4,hv⟩ hd cut box)
  have hr := (paper_common s).1.1
  have low := lower_from_hits hm sol hr (paper_hits s hm) r shape.1 (dr.samples p r)
  exact lt.trans_le (integrate_drift dr p r hr tu low)

/-- The real-law existence field supplies a solution on a small space. -/
theorem bounds_of_nonzero_start (s : PaperWitness.{v} α γ K ρ H G) (hm : μ ≠ 0)
    (given : ShapeInput α γ) : ReturnBounds (powerIndex α γ) ρ := by
  have actual := s.1
  have useOne (Ω : Type) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete Q]
      (X : Paths.Process Ω) (u : Paths.Field Ω) (sol : BoundarySolution Q F K α γ μ X u) :
      ReturnBounds (powerIndex α γ) ρ :=
    bounds_of_one_solution s hm sol given
  rcases actual with ⟨hg,rfl,rfl,ex⟩ | ⟨δ,hg,rfl,rfl,ex⟩
  · obtain ⟨Ω,m,Q,pr,F,rc,cp,W,X,u,p⟩ := ex μ hm
    exact useOne Ω Q F X u (.inl ⟨W,p.weakSolution,rfl,rfl⟩)
  obtain ⟨Ω,m,Q,pr,F,rc,cp,N,X,u,p⟩ := ex μ hm
  exact useOne Ω Q F X u (.inr ⟨δ,N,p.weakSolution,rfl,rfl⟩)

/-- Only the two original upstream components are used. -/
theorem quantitative_return_given_shape (s : PaperWitness.{v} α γ K ρ H G)
    (given : ShapeInput α γ) :
    (3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ < ρ) ∧
    (Real.sqrt (3/2) - 1/2 ≤ powerIndex α γ → powerIndex α γ ≤ 3/4 →
      9*powerIndex α γ - 13/2 < ρ) := by
  obtain ⟨ν⟩ := Local17.Physical.inhabited_state
  exact bounds_of_nonzero_start s ν.property given

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.quantitative_return_given_shape
