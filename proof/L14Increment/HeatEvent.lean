import L14Increment.Read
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
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

variable [F.IsComplete P]

def trial (J : Band a k α) (γ : ℝ) (μ ν : FiniteMeasure ℝ) (x u : Paths.Field Ω)
    (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) :=
  Real.exp (-(head ν k x f r t ω - head μ k u f r t ω) - J.charge γ x u (back f r t) t ω)

theorem Band.charge_cut (J : Band a k α) (γ : ℝ) (x u : Paths.Field Ω)
    (f : Resolve.Probe) (r : ℝ) {s : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    J.charge γ x u (back f r s) s ω = J.charge γ x u (back f r t) s ω := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
  apply integral_congr_ae
  filter_upwards with y
  have hd' : d ∈ Ioc 0 t := ⟨hd.1,hd.2.trans hst⟩
  simp only [Band.size,back,onTime,indicator_of_mem hd,indicator_of_mem hd']

theorem Pair.heat_event {J : Band a k α} {D : MarkedPRM a P F}
    {hk : 0 < k} {hc : γ ∈ Icc (0:ℝ) 1} (e : Pair J D μ ν hk hc N p)
    (h : Limit.Admissible α γ) (f : Resolve.Probe) (hr : (t:ℝ) < r)
    (ht : t < N) {s : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    let b := SHEClosed.Conditional.Scheme.power (α:=α)
    let u := stage D J.layer μ b hk hc
    let x := stage ((J.turn N p).driver D) J.layer ν b hk hc
    ∫ ω in A, trial J γ μ ν x u f r t ω ∂P =
      ∫ ω in A, trial J γ μ ν x u f r s ω ∂P := by
  intro b u x
  let E := (J.turn N p).driver D
  have eq (d : ℝ≥0) (hd : d ≤ t) :
      (∫ ω in A, trial J γ μ ν x u f r d ω ∂P) =
        Real.exp (-(start ν k f r - start μ k f r)) *
          ∫ ω in A, J.exponential D γ N p x u (back f r t) d ω ∂P := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (read_back J D μ hk hc f hr ht hd),
      ae_restrict_of_ae (read_back J E ν hk hc f hr ht hd)] with ω lu lx
    change head μ k u f r d ω = start μ k f r + D.value (J.noise γ u (back f r t)) d ω at lu
    change head ν k x f r d ω = start ν k f r + E.value (J.noise γ x (back f r t)) d ω at lx
    rw [trial,lu,lx,J.charge_cut γ _ _ _ _ hd,Band.exponential,← Real.exp_add]
    unfold E
    congr 1
    ring
  rw [eq t le_rfl,eq s hst]
  exact congrArg (Real.exp (-(start ν k f r - start μ k f r)) * ·)
    (e.laplace h (back_good f r t) (back_pos f r t) (back_within _ _ ht) hst ha)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.charge_cut
#print axioms SHEUnified.L14Increment.Pair.heat_event
