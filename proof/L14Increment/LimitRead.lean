import L14Increment.Rows
import L14Increment.Transfer

/-! A sufficient convergence criterion uses only two heat readings and
two spacetime energy convergences, all on the same realization. -/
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

open Local17.Physical Group12.Increment L14Amplitude
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
  {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1} {φ : ℕ → ℕ} {Z : Paths.Process Ω}

def weight (Z : Paths.Process Ω) (x u : Paths.Field Ω) (a j : ℝ) :=
  Resolve.tilt Z (excessField j u (Group12.Increment.gap x u)) a j

theorem weight_meas (hz : Adapted F Z) (hx : Paths.PredictableField F.predictable x)
    (hu : Paths.PredictableField F.predictable u) (a j : ℝ)
    (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) :
    Measurable (weight Z x u a j f r t) := by
  have hv : Paths.PredictableField F.predictable (Group12.Increment.gap x u) := by
    unfold Paths.PredictableField at *
    exact hx.sub hu
  exact (((f.flow (r-t)).measurable.comp (hz t)).mul
    (Resolve.Untilt.charge_adapted (field_pred hu hv j) a j f r t).neg.exp).mono (F.le t) le_rfl


def Observes (R : Rows i hg ν δ) (φ : ℕ → ℕ) (ξ : ℕ → Base i)
    (Z : Paths.Process Ω) (x u : Paths.Field Ω) (ω : Ω) (f : Resolve.Probe)
    (r : ℝ) (t : ℝ≥0) : Prop :=
  Energy (slab t) (fun n => slice (R.top (φ n)) (ξ n)) (slice x ω) ∧
  Energy (slab t) (fun n => slice (R.low (φ n)) (ξ n)) (slice u ω) ∧
  Tendsto (fun n =>
    head (ν+δ) (φ n+2) (R.top (φ n)) f r t (ξ n) -
    head ν (φ n+2) (R.low (φ n)) f r t (ξ n))
    atTop (𝓝 (Gaussian.pair (Z t ω) (f.flow (r-t)).f))

variable {Λ : Type*} [MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {σ : ℕ → Λ → Base i} {ρ : Λ → Ω} {R : Rows i hg ν δ}

theorem row_tendsto (hφ : StrictMono φ) (ht : ∀ n, t < ((φ n+2:ℕ):ℝ≥0))
    (hσ : ∀ n, MeasurePreserving (σ n) Q (law i)) {f : Resolve.Probe}
    (obs : ∀ᵐ y ∂Q, Observes R φ (fun n => σ n y) Z x u (ρ y) f r t) :
    ∀ᵐ y ∂Q, Tendsto (fun n => R.test (φ n) f r t (σ n y)) atTop
      (𝓝 (weight Z x u (orderedAlpha i) (orderedAlpha i*γ) f r t (ρ y))) := by
  filter_upwards [obs,ae_all_iff.mpr (fun n =>
    (hσ n).quasiMeasurePreserving.ae (R.order (φ n) (ht n)))] with y h l
  obtain ⟨hx,hu,hd⟩ := h
  have hc := charge_limit i hg hφ (fun n => R.top (φ n)) (fun n => R.low (φ n))
    (fun n => σ n y) x u (ρ y) f r t hx hu l
  rw [weight,Resolve.tilt,Resolve.Probe.test,← Real.exp_add,← sub_eq_add_neg]
  exact Real.continuous_exp.continuousAt.tendsto.comp (hd.neg.sub hc)

omit [IsProbabilityMeasure P] in
theorem row_integral (hφ : StrictMono φ) (ht : ∀ n, t < ((φ n+2:ℕ):ℝ≥0))
    (hρ : MeasurePreserving ρ Q P) (hσ : ∀ n, MeasurePreserving (σ n) Q (law i))
    (hz : Adapted F Z) (hx : Paths.PredictableField F.predictable x)
    (hu : Paths.PredictableField F.predictable u) {f : Resolve.Probe}
    (hr : (t:ℝ) < r) {A : Set Ω} {B : ℕ → Set (Base i)}
    (mA : MeasurableSet A) (mB : ∀ n, MeasurableSet (B n))
    (ev : ∀ᵐ y ∂Q, ∀ᶠ n in atTop, σ n y ∈ B n ↔ ρ y ∈ A)
    (obs : ∀ᵐ y ∂Q, Observes R φ (fun n => σ n y) Z x u (ρ y) f r t) :
    Tendsto (fun n => ∫ z in B n, R.test (φ n) f r t z ∂law i) atTop
      (𝓝 (∫ ω in A, weight Z x u (orderedAlpha i) (orderedAlpha i*γ) f r t ω ∂P)) :=
  transfer hρ hσ mA mB (weight_meas hz hx hu _ _ _ _ _) (fun n => R.test_meas (φ n) f r t)
    (fun n => R.test_bound _ f hr (ht n)) ev (row_tendsto hφ ht hσ obs)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.weight_meas
#print axioms SHEUnified.L14Increment.row_tendsto
#print axioms SHEUnified.L14Increment.row_integral
