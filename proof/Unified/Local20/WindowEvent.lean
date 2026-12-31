import Unified.Local20.WindowWitness

/-! Equality on a branch of the stopping partition is proved from the
defining UCP approximations. Neither filtration is enlarged in this step. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {L : Filtration ℝ≥0 m} {E : MarkedPRM a P L} {A : Set Ω}

theorem integral_event {H K : Ω → Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (hi : IsIntegral D H I) (hj : IsIntegral E K J)
    (hd : ∀ ω ∈ A, D.N ω = E.N ω) (he : ∀ ω ∈ A, H ω = K ω) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ t, I t ω = J t ω := by
  classical
  let R := fun t ω => if ω ∈ A then J t ω else I t ω
  have hr : IsIntegral D H R := by
    intro T ε hε
    have ht := (hi T ε hε).add (hj T ε hε)
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
      (fun n => (measure_mono ?_).trans (measure_union_le _ _))
    rintro ω ⟨t,ht',hw⟩
    by_cases ha : ω ∈ A
    · right
      refine ⟨t,ht',?_⟩
      simpa only [R,ite_eq_left ha,hd ω ha,he ω ha] using hw
    · left
      exact ⟨t,ht',by simpa only [R,ite_eq_right ha] using hw⟩
  filter_upwards [hi.unique hr] with ω hw ha t
  simpa only [R,ite_eq_left ha] using hw t

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {U V : Ω → Field} {M N : ℝ≥0 → Ω → Hilbert}

theorem jump_event [F.IsComplete P] [L.IsComplete P]
    (j : Tail.Jump e D (driver U) 0 1 univ M)
    (k : Tail.Jump e E (driver V) 0 1 univ N)
    (hd : ∀ ω ∈ A, D.N ω = E.N ω) (he : ∀ ω ∈ A, U ω = V ω) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ t, M t ω = N t ω := by
  have hk (i) := integral_event (j.2.2 i).isIntegral (k.2.2 i).isIntegral hd
    (by
      intro ω hw
      funext z
      simp only [markedSlice,driver,Tail.component,he ω hw])
  filter_upwards [ae_all_iff.mpr hk] with ω hω hw t
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hω i hw t

omit [IsProbabilityMeasure P] in
theorem choose_event {Q : Ω → ℝ≥0 → Prop} (hf : (range τ).Finite)
    (he : ∀ t ∈ range τ, ∀ᵐ ω ∂P, τ ω = t → Q ω t) :
    ∀ᵐ ω ∂P, Q ω (τ ω) := by
  filter_upwards [ae_ball_iff hf.countable |>.mpr he] with ω hw
  exact hw (τ ω) (mem_range_self _) rfl

omit [IsProbabilityMeasure P] in
theorem paste_weighted (hτ : Stopped F τ) (hf : (range τ).Finite)
    {U : (Ω → ℝ≥0) → Ω → Field}
    (locality : ∀ ω t, τ ω = t → U τ ω = U (fun _ => t) ω)
    (hi : ∀ t ∈ range τ, FiniteWeighted P 2 (U (fun _ => t))) :
    FiniteWeighted P 2 (U τ) := by
  refine ⟨choose_event (Q := fun ω _ => Measurable (U τ ω)) hf ?_,
    choose_event (Q := fun ω _ => eLpNorm' (weight • U τ ω) 2 slab ≠ ∞) hf ?_,
    paste_integrable hf ?_⟩
  · intro t ht
    filter_upwards [(hi t ht).meas] with ω hw he
    rwa [locality ω t he]
  · intro t ht
    filter_upwards [(hi t ht).finite] with ω hw he
    rwa [locality ω t he]
  · intro t ht
    refine (hi t ht).integrable.integrableOn.congr ?_
    filter_upwards [ae_restrict_mem (F.le t _ (event_meas hτ t))] with ω hw
    simp only [normAt,locality ω t hw]

end Unified.Local20.Window

#check Unified.Local20.Window.jump_event
#print axioms Unified.Local20.Window.integral_event
#print axioms Unified.Local20.Window.jump_event
#print axioms Unified.Local20.Window.paste_weighted
