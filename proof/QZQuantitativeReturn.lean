import QZSpatial

/-! The two inequalities use the one exponent of the same physical kernel.
Neither an auxiliary eigenpair nor an assumption on k+ρ is used. -/
noncomputable section
open MeasureTheory Set SheTheorem
open scoped NNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex actualLaw)
open Theory14 (BoundarySolution)
universe v

/-- The exact two ranges including both occurrences of 3/4. -/
def ReturnBounds (k ρ : ℝ) : Prop :=
  (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
  (k₀ ≤ k → k ≤ 3/4 → 9*k - 13/2 < ρ)

def ShapeInput (α γ : ℝ) : Prop :=
  let j := α*γ
  let k := powerIndex α γ
  Regime α j k → ∃ P : Polys, Shape α j k P

/-- Only the χ tensor test of the original distributional drift is needed.
The drift input refers to the physical process in the original filtration. -/
def DriftInput (K : Law) (α γ : ℝ) : Prop :=
  let j := α*γ
  let k := powerIndex α γ
  Regime α j k → ∀ (P : Polys) (τ : ℝ), DriftSign α j k τ P →
    ∀ (μ : FiniteMeasure ℝ) (Ω : Type v) [m : MeasurableSpace Ω]
      (Q : Measure Ω) [IsProbabilityMeasure Q] (F : Filtration ℝ≥0 m)
      [F.IsRightContinuous] [F.IsComplete Q] (X : Paths.Process Ω) (u : Paths.Field Ω),
      BoundarySolution Q F K α γ μ X u → DriftData Q X α j k τ P

variable {α γ k ρ : ℝ} {K : Law}

theorem k₀_le : k₀ ≤ 3/4 := by
  unfold k₀
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),
    sq_nonneg (Real.sqrt (3/2)-5/4)]

theorem branches (b : k₀ ≤ k → k < 1 → σ k < ρ) : ReturnBounds k ρ := by
  constructor
  · intro lo hi
    simpa only [σ_upper lo] using b (k₀_le.trans lo) hi
  intro lo hi
  have kp : 0 < k := by unfold k₀ at lo; linarith [root_lower]
  simpa only [σ_lower kp hi] using b lo (by linarith)

theorem quantitative_return_from_solution
    {μ : FiniteMeasure ℝ} {Ω : Type v} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    [F.IsRightContinuous] [F.IsComplete Q] {X : Paths.Process Ω} {u : Paths.Field Ω}
    (hμ : μ ≠ 0) (sol : BoundarySolution Q F K α γ μ X u)
    (ha : 1 < α) (ht : α ≤ 2) (hj : 1 ≤ α*γ) (hj' : α*γ < 3*(α-1)/2)
    (hr : 0 < ρ) (_hu : ρ < 1/2) (br : BoxReturn K (powerIndex α γ) ρ)
    (shape : ShapeInput α γ) (drift : DriftInput.{v} K α γ) :
    ReturnBounds (powerIndex α γ) ρ := by
  apply branches
  intro lo hi
  have r : Regime α (α*γ) (powerIndex α γ) := ⟨ha,ht,hj,hj',rfl,lo,hi⟩
  obtain ⟨P,ok⟩ := shape r
  obtain ⟨τ,lt,tu,sign⟩ := improve_exponent r ok
  have test := drift r P τ sign μ Ω Q F X u sol
  have path := (sol.data hμ zero_lt_one).1.1
  have lb := physical_lower hμ sol hr br r ok.1 (test.samples path r)
  exact lt.trans_le (integrate_drift test path r hr tu lb)

/-- The nonzero start is available from the original existence theorem
in the same universe as the white or jump kernel. -/
theorem quantitative_return (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (ht : α ≤ 2) (hj : 1 ≤ α*γ) (hj' : α*γ < 3*(α-1)/2)
    (hr : 0 < ρ) (hu : ρ < 1/2) (br : BoxReturn K (powerIndex α γ) ρ)
    (shape : ShapeInput α γ) (drift : DriftInput.{v} K α γ) :
    (3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ < ρ) ∧
    (Real.sqrt (3/2) - 1/2 ≤ powerIndex α γ → powerIndex α γ ≤ 3/4 →
      9*powerIndex α γ - 13/2 < ρ) := by
  obtain ⟨ν⟩ := Local17.Physical.inhabited_state
  rcases actual with ⟨hg,rfl,rfl,ex⟩ | ⟨δ,hg,rfl,rfl,ex⟩
  · obtain ⟨Ω,m,Q,pr,F,rc,cp,W,X,u,s⟩ := ex ν.val ν.property
    have sol : BoundarySolution Q F (Shift.whiteKernel.{v} hg) 2 γ ν.val X u :=
      .inl ⟨W,s.weakSolution,rfl,rfl⟩
    exact quantitative_return_from_solution ν.property sol ha ht hj hj' hr hu br shape drift
  obtain ⟨Ω,m,Q,pr,F,rc,cp,N,X,u,s⟩ := ex ν.val ν.property
  have sol : BoundarySolution Q F (Shift.jumpKernel.{v} (b := δ) hg) δ.val γ ν.val X u :=
    .inr ⟨δ,N,s.weakSolution,rfl,rfl⟩
  exact quantitative_return_from_solution ν.property sol ha ht hj hj' hr hu br shape drift

theorem ReturnBounds.downstream (b : ReturnBounds k ρ) :
    (3/4 ≤ k → k < 1 → 1-k ≤ ρ) ∧
      (Real.sqrt (3/2)-1/2 < k → k < 3/4 → 9*k-13/2 ≤ ρ) :=
  ⟨fun l u => (b.1 l u).le,fun l u => (b.2 l.le u.le).le⟩

end Unified.QuantZoom
