import Unified.DotTakeover.ShapeCutoff
import Unified.Local16.Atom
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableFloor
open Unified.Theory09 ShapeCutoff

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}

/-- The actual compensated test projection has only nonnegative jumps for
nonnegative tests. The argument includes times without a Poisson atom. -/
theorem nonneg_test_jump (S : LocalSolution D γ μ X u) {f : ℝ → ℝ}
    (hf : Gaussian.IsTest f) (hn : ∀ x, 0 ≤ f x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      Gaussian.pair (Function.leftLim (fun s => X s ω) t) f ≤ Gaussian.pair (X t ω) f := by
  obtain ⟨I,hI,_,_,hc,he⟩ := S.test_version hf
  filter_upwards [he,S.paths.cadlag,Unified.Local16.compensated_fibre hI] with ω hw hd hj
  intro t ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have h₁ := ((pair_cont hf).tendsto _).comp (hd.tendsto_nhdsLT_leftLim t)
  have h₂ := (tendsto_const_nhds (x := Gaussian.pair μ f) |>.add
    ((drift_cont_left (hw t).1).const_mul (1/2:ℝ))).add
      ((hc ω).tendsto_nhdsLT_leftLim t)
  have heq := tendsto_nhds_unique h₁ (h₂.congr' (.of_forall fun r => (hw r).2.symm))
  have heq' := tendsto_nhds_unique ((tendsto_const_nhds (x := I t ω)).sub
      ((hc ω).tendsto_nhdsLT_leftLim t)) (hj t ht)
  have hpos : 0 ≤ ∫ p in Unified.Local16.fibre t, markField γ u f ω p ∂D.N ω := by
    apply integral_nonneg
    intro p
    unfold markField
    exact mul_nonneg (mul_nonneg (hn _) (Real.rpow_nonneg (by positivity) _)) (le_max_right _ _)
  rw [← heq'] at hpos
  rw [(hw t).2,heq]
  linarith

theorem nonneg_bounded_jump (S : LocalSolution D γ μ X u) {f : ℝ → ℝ}
    (hf : BoundedTest f) (hn : ∀ x, 0 ≤ f x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      Gaussian.pair (Function.leftLim (fun s => X s ω) t) f ≤ Gaussian.pair (X t ω) f := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => nonneg_test_jump S (cutApprox_test hf n)
    (fun x => mul_nonneg (cutTest_unit n x).1 (hn x)))] with ω h
  intro t ht
  exact le_of_tendsto_of_tendsto (cutApprox_pair_tendsto hf _).1
    (cutApprox_pair_tendsto hf _).1 (.of_forall fun n => h n t ht)

theorem stable_terminal_floor (S : LocalSolution D γ μ X u) {A : ℝ} (hA : 0 < A)
    (hf : BoundedTest (heatKernel (A/2))) (n : ℕ) (T t : ℝ≥0) :
    let σ := shapeStop X u A (a.val*γ) n T t
    ∀ᵐ ω ∂P, X (endTime σ T ω) ω = μ ∨
      (1/(n:ℝ) ≤ anchor A (X (endTime σ T ω) ω) ∧ 1/(n:ℝ) ≤ anchor A μ) := by
  intro σ
  filter_upwards [nonneg_bounded_jump S hf (fun x => heatKernel_nonneg _ _),S.paths.cadlag,S.paths.initial] with ω hc hd hi
  let s := endTime σ T ω
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs|hs
  · exact Or.inl ((congrArg (fun r => X r ω) hs.symm).trans hi)
  have hle : (s : WithTop ℝ≥0) ≤ σ ω :=
    (endTime_eq (σ := σ) (t := T) (fun ω => (min_le_right ..).trans
      ((min_le_left ..).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..)))) ω).le
  simp only [σ,shapeStop,le_min_iff,WithTop.coe_le_coe] at hle
  have he := anchor_left hd hA hs hle.2.2.1
  exact Or.inr ⟨he.trans (hc s hs),le_of_not_gt fun h => hle.2.2.1.not_gt
    ((floorStop_lt A n s).mpr ⟨0,hs,by simpa only [hi] using h⟩)⟩

#print axioms nonneg_test_jump
#print axioms nonneg_bounded_jump
#print axioms stable_terminal_floor
end Unified.DotTakeover.StableFloor
