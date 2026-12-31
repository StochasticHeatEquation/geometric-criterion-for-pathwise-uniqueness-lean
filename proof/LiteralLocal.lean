import GridLocalDone

/-! Literal local comparison on each of the two original drivers.
The bound on b, the error constant and the forcing predictability are
exhibited explicitly. The signed initial value uses its Jordan parts. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {ι : Type*} [Countable ι]
    {e : HilbertBasis ι ℝ Hilbert} {W : WhiteNoise P F}
    {σ : Ω → SignedMeasure ℝ} {b U R : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}

omit m in
theorem signed_start_read (σ : Ω → SignedMeasure ℝ) (ω : Ω) :
    (signedStart σ ω : Field) =ᵐ[slab] fun z => weight z *
      (HeatStart.evolve (posStart (σ ω)) z.1 z.2 - HeatStart.evolve (negStart (σ ω)) z.1 z.2) := by
  filter_upwards [Lp.coeFn_sub (start (posStart ∘ σ) ω) (start (negStart ∘ σ) ω),
    init_weighted (posStart (σ ω)),init_weighted (negStart (σ ω))] with z he hp hn
  unfold signedStart
  rw [Pi.sub_apply,he,Pi.sub_apply,mul_sub]
  exact congrArg₂ (· - ·) hp hn

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem input_pred (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (pr : Tail.Pred F (readField R)) :
    Tail.Pred F (readField (forcing b U R)) :=
  Measurable.add (Measurable.mul pb pu) pr

theorem comparison_constants (α k : ℝ) :
    0 < threshold α k ∧ 0 < errorCost k := ⟨threshold_pos _ _,errorCost_pos _⟩

theorem original_stable {D : Stable.MarkedPRM a P F}
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P a.val R)
    (pu : Tail.Pred F (readField U)) (pr : Tail.Pred F (readField R))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M) :
    ∃ V Z, Tail.Pred F (readField V) ∧ FiniteWeighted P 2 V ∧
      Tail.Jump e D (driver (linearInput b V)) 0 1 univ Z ∧
      Mild P (signedStart σ) Z V ∧ Estimates P F σ U V R a.val (errorCost (stableCost a)) := by
  exact stable_initial he hi hb pb iu ir (input_pred pb pu pr) hu j

theorem original_white
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) 
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P 2 R)
    (pu : Tail.Pred F (readField U)) (pr : Tail.Pred F (readField R))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Walsh W e (driver_pred (input_pred pb pu pr))
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu ir) M) :
    ∃ (V : Ω → Field) (Z : ℝ≥0 → Ω → Hilbert) (pv : Tail.Pred F (readField V))
      (iv : FiniteWeighted P 2 V),
      Tail.Walsh W e (driver_pred (linear_pred pb pv))
        (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv) Z ∧
      Mild P (signedStart σ) Z V ∧
      Estimates P F σ U V R 2 (errorCost (Tail.gaussConst 1)) := by
  exact white_initial_done he hi hb pb iu ir (input_pred pb pu pr) hu j

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.signed_start_read
#print axioms Unified.Local20.DC30.signed_start_read
#check Unified.Local20.DC30.original_stable
#print axioms Unified.Local20.DC30.original_stable
#check Unified.Local20.DC30.original_white
#print axioms Unified.Local20.DC30.original_white
