import Actual.WhiteLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit

open Stable SheTheorem Gaussian
open scoped CompactlySupported
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {v : Paths.Field Ω}
    {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : ∀ n, Ωn n → E} {Z : Ω → E} {idx : Record}
    {Dn : ∀ n, Ωn n → ArrayR} {A : Ω → ArrayR} {k : ℕ → ℕ} {a γ : ℝ}
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {u : ∀ n, Paths.Field (Ωn n)} {δ : Index} {B : ∀ n, MarkedPRM δ (Pn n) (Fn n)}
    {H : ℝ≥0 → Test → Ω → ℝ} {μ : FiniteMeasure ℝ}

/-- Only the compactly supported smooth tests are required at finite stages. -/
def StageEq (P : Measure Ω) (μ : FiniteMeasure ℝ) (k : ℕ)
    (N : Ω → Measure Point) (ν : Measure Point) (b : Scheme a) (γ : ℝ) (u : Paths.Field Ω) :=
  ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P,
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    (∫ y, (u t.toNNReal ω y : ℝ) * f y) = (∫ y, HeatStart.evolve μ (1 / (k:ℝ)) y * f y) +
      1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (u s.toNNReal ω y : ℝ) * deriv (deriv f) y) +
      finiteTrace N ν (marked b γ k u) f.toBoundedContinuousFunction ω t

/-- Full averaged identity and path reconstruction, including mass and uniqueness. -/
def Recovered (P : Measure Ω) (F : Filtration ℝ≥0 m) (a : ℝ) (μ : FiniteMeasure ℝ)
    (v : Paths.Field Ω) (H : ℝ≥0 → Test → Ω → ℝ) :=
    Averaged P μ v H ∧
    (∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (v t.toNNReal ω y : ℝ)) = μ.toMeasure.real univ + H t.toNNReal (flat 1) ω) ∧
    ∃ Y : Paths.Process Ω, Paths.WeakData P F a μ Y v ∧
      (∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure.real univ = total μ H ω t) ∧
      (∀ f, IsTest f → Integrable f (μ : Measure ℝ) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Integrable f (Y t ω : Measure ℝ) ∧
        Integrable (deriv (deriv f)) (Y t ω : Measure ℝ) ∧
        IntegrableOn (drift Y f ω) (Ioc 0 (t : ℝ)) volume ∧
        pair (Y t ω) f = pair μ f + (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift Y f ω s)
          + H t (fun z => f z.2) ω) ∧
      ∀ R : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => R t ω)) →
        Paths.RepresentsLeft P R v → ∀ᵐ ω ∂P, ∀ t, Y t ω = R t ω

theorem recover_limit (L : ∀ n, Layer δ (k n)) (hk : Tendsto k atTop atTop)
    (b : Scheme a) (h : Admissible a γ)
    (hr : Coords read) (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hz : represents P read Z v) (hv : Paths.PredictableField F.predictable v)
    (eq : ∀ n, StageEq (Pn n) μ (k n) (fun ω => select (L n) ((B n).N ω))
      (select (L n) (intensity δ)) b γ (u n))
    (hi : Realized P F a (amplitude b γ v) H)
    (law : ApproxLaw Pn P X Z Dn A (fun n => pre (B n) (L n) b γ (u n)) H) :
    Recovered P F a μ v H :=
  scheme_chain X Z read Dn A μ k hk _ _ u b h.power h.sub hv (represented_local hr hz hv) hi
    hr.toL1Read hz Fn hu hx (fun n => boxes (B n) (L n)) (fun f hf n => eq n f hf) law

end SHEClosed.Actual.Limit
