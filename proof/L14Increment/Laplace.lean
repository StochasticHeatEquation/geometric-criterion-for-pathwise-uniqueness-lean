import L14Increment.Area
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
variable {N : ℕ} {g : Test} {x u : Paths.Field Ω} {p : Control F}
variable [F.IsComplete P]

namespace Band
variable (J : Band a k α) (D : MarkedPRM a P F)

def exponential (γ : ℝ) (N : ℕ) (p : Control F) (x u : Paths.Field Ω) (g : Test)
    (t : ℝ≥0) (ω : Ω) :=
  let E := (J.turn N p).driver D
  Real.exp (-(E.value (J.noise γ x g) t ω - D.value (J.noise γ u g) t ω) -
    J.charge γ x u g t ω)

theorem finite_laplace (h : Limit.Admissible α γ)
    (hg : Mild.Good g) (hn : ∀ z, 0 ≤ g z) (ht : Limit.Within N g)
    (hx : Paths.PredictableField F.predictable x) (hu : Paths.PredictableField F.predictable u)
    (e : ∀ᵐ ω ∂P, Aligned γ N k α p x u ω)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    ∫ ω in A, J.exponential D γ N p x u g t ω ∂P =
    ∫ ω in A, J.exponential D γ N p x u g s ω ∂P := by
  let G := J.difference γ N p x u g
  have hX : SimpleWindow a F (J.noise γ x g) := Limit.active_window _ _ h hg ht hx
  have hU : SimpleWindow a F (J.noise γ u g) := Limit.active_window _ _ h hg ht hu
  have hw : SimpleWindow a F G := (J.turn N p).diff_window hX hU
  have hv := (J.turn N p).diff_value D hX hU (e.mono fun ω he => by
    rintro ⟨s,y,z⟩
    exact sub_nonneg.mp (J.align h hn ht he s y z).2)
  have eq (r : ℝ≥0) :
      ∫ ω in A, J.exponential D γ N p x u g r ω ∂P =
        ∫ ω in A, Laplace.density a G (D.value G) r ω ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae e,ae_restrict_of_ae hv] with ω he ve
    change _ = Real.exp (-(D.value ((J.turn N p).diff (J.noise γ x g) (J.noise γ u g)) r ω) -
      Laplace.area a (J.difference γ N p x u g) r ω)
    rw [ve r,J.diff_area h hg hn ht hx hu he r]
    rfl
  rw [eq,eq]
  exact Laplace.finite_event D hw (fun _ => le_max_right ..) hst ha

end Band

theorem Pair.laplace {J : Band a k α} {D : MarkedPRM a P F}
    {hk : 0 < k} {hc : γ ∈ Icc (0:ℝ) 1} (e : Pair J D μ ν hk hc N p)
    (h : Limit.Admissible α γ) (hg : Mild.Good g) (hn : ∀ z, 0 ≤ g z) (ht : Limit.Within N g)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    let b := SHEClosed.Conditional.Scheme.power (α:=α)
    let u := stage D J.layer μ b hk hc
    let x := stage ((J.turn N p).driver D) J.layer ν b hk hc
    ∫ ω in A, J.exponential D γ N p x u g t ω ∂P =
      ∫ ω in A, J.exponential D γ N p x u g s ω ∂P := by
  obtain ⟨hp,ho,_⟩ := e
  exact J.finite_laplace D h hg hn ht (stage_pred _ _ _ _ _ _) (stage_pred _ _ _ _ _ _)
    ((hp.and ho).mono fun _ hw => hw) hst ha

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.finite_laplace
#print axioms SHEUnified.L14Increment.Pair.laplace
