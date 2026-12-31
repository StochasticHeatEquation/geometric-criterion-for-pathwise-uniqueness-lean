import Unified.Theory11.NoiseVarianceLaw14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Couple Unified.Stable
open scoped NNReal ENNReal Topology
namespace SHEG14.VarianceLaw
universe u v
variable {Ω : Type u} {Δ : Type v} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {V : WhiteNoise Q G}
    {D : MarkedPRM a P F} {J : MarkedPRM a Q G}
    {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}
    {A : Paths.Process Δ} {x : Paths.Field Δ}

def massObservable {Ω : Type*} (Z : Paths.Process Ω) (ω : Ω) :=
  Real.arctan ((Z 2 ω).mass : ℝ)

theorem massObservable_meas (ha : Adapted F Z) : Measurable (massObservable Z) :=
  Real.continuous_arctan.measurable.comp (Clock.measurable_mass.comp ((ha 2).mono (F.le 2) le_rfl))

theorem massObservable_integrable (ha : Adapted F Z) : Integrable (massObservable Z) P := by
  apply (MemLp.of_bound (massObservable_meas ha).aestronglyMeasurable (Real.pi/2)
    (ae_of_all P fun ω => ?_) : MemLp (massObservable Z) 2 P).integrable one_le_two
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩

/-- Exact variance separation after transfer to a standard-Borel-core
realization of the same canonical path/driver law.  The existence of this
realization is a separate explicit transfer obligation, not asserted here. -/
theorem white_on_transferred_joint (h : Gaussian.Solution W γ μ Z u)
    (k : Gaussian.Solution V γ μ A x) (hc : Core Q)
    (he : P.map (fun ω => (massObservable Z ω,whiteCode W ω)) =
      Q.map (fun y => (massObservable A y,whiteCode V y)))
    (hp : detected P (whiteInput W) Z) : WhiteSeparation.{v} γ μ := by
  have hi := massObservable_integrable (P:=P) h.paths.adapted
  have hj := massObservable_integrable (P:=Q) k.paths.adapted
  have hv := residual_joint_law (massObservable_meas h.paths.adapted)
    (massObservable_meas k.paths.adapted) (measurable_whiteCode W) (measurable_whiteCode V) hi he
  have heq := (white_code_residual _ hi).symm.trans (hv.trans (white_code_residual _ hj))
  have hk : detected Q (whiteInput V) A := by
    unfold detected at hp ⊢
    change 0 < ∫ y, condVar (whiteInput V) (massObservable A) Q y ∂Q
    rw [← residual_eq_condVar (whiteInput_le V),← heq,residual_eq_condVar (whiteInput_le W)]
    exact hp
  exact white_variance hc k hk

theorem jump_on_transferred_joint (h : LocalSolution D γ μ Z u)
    (k : LocalSolution J γ μ A x) (hc : Core Q)
    (he : P.map (fun ω => (massObservable Z ω,jumpCode D ω)) =
      Q.map (fun y => (massObservable A y,jumpCode J y)))
    (hp : detected P (jumpInput D) Z) : JumpSeparation.{v} a γ μ := by
  have hi := massObservable_integrable (P:=P) h.paths.adapted
  have hj := massObservable_integrable (P:=Q) k.paths.adapted
  have hv := residual_joint_law (massObservable_meas h.paths.adapted)
    (massObservable_meas k.paths.adapted) (measurable_jumpCode D) (measurable_jumpCode J) hi he
  have heq := (jump_code_residual _ hi).symm.trans (hv.trans (jump_code_residual _ hj))
  have hk : detected Q (jumpInput J) A := by
    unfold detected at hp ⊢
    change 0 < ∫ y, condVar (jumpInput J) (massObservable A) Q y ∂Q
    rw [← residual_eq_condVar (jumpInput_le J),← heq,residual_eq_condVar (jumpInput_le D)]
    exact hp
  exact jump_variance hc k hk

end SHEG14.VarianceLaw
#print axioms SHEG14.VarianceLaw.white_on_transferred_joint
#print axioms SHEG14.VarianceLaw.jump_on_transferred_joint
