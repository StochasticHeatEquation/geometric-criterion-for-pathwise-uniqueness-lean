import L14Increment.LimitRead

/-! A joint limit remains to be constructed. This file neither assumes
a limiting Laplace identity nor equates marginal convergence with joint
convergence. Both times use one realization and one past event. -/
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


open Local17.Physical Group12.Increment
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
  {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1} {Z : Paths.Process Ω}

def Compatible (R : Rows i hg ν δ) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Z : Paths.Process Ω) (x u : Paths.Field Ω) : Prop :=
  ∀ (f : Resolve.Probe) (r : ℝ) (s t : ℝ≥0), s ≤ t → (t:ℝ) < r →
  ∀ A : Set Ω, MeasurableSet[F s] A →
  ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (_ : ∀ n, t < ((φ n+2:ℕ):ℝ≥0))
    (B : ℕ → Set (Base i)) (_ : ∀ n, MeasurableSet[past i s] (B n))
    (Λ : Type) (_ : MeasurableSpace Λ) (Q : Measure Λ) (_ : IsProbabilityMeasure Q)
    (ρ : Λ → Ω) (σ : ℕ → Λ → Base i),
    MeasurePreserving ρ Q P ∧ (∀ n, MeasurePreserving (σ n) Q (law i)) ∧
    (∀ᵐ y ∂Q, ∀ᶠ n in atTop, σ n y ∈ B n ↔ ρ y ∈ A) ∧
    (∀ᵐ y ∂Q, Observes R φ (fun n => σ n y) Z x u (ρ y) f r s) ∧
    (∀ᵐ y ∂Q, Observes R φ (fun n => σ n y) Z x u (ρ y) f r t)

theorem Compatible.tilt {R : Rows i hg ν δ} (h : Compatible R P F Z x u)
    (hz : Adapted F Z) (hx : Paths.PredictableField F.predictable x)
    (hu : Paths.PredictableField F.predictable u) :
    Resolve.TiltEquation P F Z (excessField (orderedAlpha i * γ) u (Group12.Increment.gap x u))
      (orderedAlpha i) (orderedAlpha i * γ) := by
  intro f r s t st tr A ma
  obtain ⟨φ,hφ,ht,B,mb,Λ,mΛ,Q,q,ρ,σ,hρ,hσ,e,l,k⟩ := h f r s t st tr A ma
  have mA := F.le s _ ma
  have mB n := (past i).le s _ (mb n)
  have top := row_integral hφ ht hρ hσ hz hx hu tr mA mB e k
  have low := row_integral hφ (fun n => st.trans_lt (ht n)) hρ hσ hz hx hu
    ((NNReal.coe_le_coe.mpr st).trans_lt tr) mA mB e l
  exact tendsto_nhds_unique top (low.congr' (Eventually.of_forall fun n =>
    (R.test_event (φ n) f tr (ht n) st (mb n)).symm))

def LimitInput (i : Option Stable.Index) {γ : ℝ} (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ν δ : FiniteMeasure ℝ) : Prop :=
  ∃ (R : Rows i hg ν δ) (w : OrderedWeakPair.{0} i γ ν δ),
    letI := w.m
    ∃ x u : Paths.Field w.Ω, Paths.PredictableField w.F.predictable x ∧
      Paths.PredictableField w.F.predictable u ∧ Paths.RepresentsLeft w.P w.X x ∧
      Paths.RepresentsLeft w.P w.U u ∧ Compatible R w.P w.F w.Z x u

theorem LimitInput.gap (h : LimitInput i hg ν δ) :
    ∃ w : OrderedWeakPair.{0} i γ ν δ, GapEquation w := by
  obtain ⟨R,w,x,u,hx,hu,rx,ru,co⟩ := h
  letI := w.m
  letI := w.pr
  exact ⟨w,x,u,hx,hu,rx,ru,co.tilt w.adapted hx hu⟩

theorem coupling_of_limits (h : 1/α ≤ γ ∧ γ < 1)
    (limits : ∀ i : Option Stable.Index, ∀ e : orderedAlpha i = α,
      ∀ ν δ : FiniteMeasure ℝ, ν ≠ 0 → δ ≠ 0 → moment δ 4 < 1 → moment δ 4 < moment ν 4 →
        LimitInput i (by rw [e]; exact h) ν δ) : GapCoupling α γ := by
  intro i e ν δ nv nd s l
  exact (limits i e ν δ nv nd s l).gap

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Compatible.tilt
#print axioms SHEUnified.L14Increment.LimitInput.gap
#print axioms SHEUnified.L14Increment.coupling_of_limits
