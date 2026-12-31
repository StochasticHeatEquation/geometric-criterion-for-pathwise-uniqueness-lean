import FinitePassage.Transport

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open Tight PathSpace.Group08 SHEUnified.K2.FilteredPlane
open SHEG14.V8 (Observed)
attribute [local instance] measure_borel measure_countable
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {δ : Index} {t : ℝ≥0}
    {X : ∀ n, Paths.Process (Ωn n)} {γ : ℝ} {k : ℕ → ℕ}

theorem gaussian_lift_terminal (N : ∀ n, Ωn n → Measure Point)
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    (prm : ∀ n, Lift (Pn n) (Fn n) (N n) (atomic δ (hp n)))
    (hx : ∀ n, Carries (Pn n) (X n)
      (physicalField (N n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))) :
    TerminalLaws Pn X t (GaussianAt γ μ t) := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  refine ⟨_,?_,gaussian_laws μ hp hk (fun _ => madeDriver δ) hg hg' ht⟩
  intro n
  exact (prm n).version μ .power (hp n) h (hx n) ht

theorem stable_lift_terminal (N : ∀ n, Ωn n → Measure Point)
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    (prm : ∀ n, Lift (Pn n) (Fn n) (N n) (truncated δ (hp n)))
    (hx : ∀ n, Carries (Pn n) (X n)
      (physicalField (N n) (truncated δ (hp n)) μ (.power (α:=δ.val)) (hp n) (stable_range δ hg hg'))) :
    TerminalLaws Pn X t (StableAt δ γ μ t) := by
  have h : Admissible δ.val γ := ⟨δ.property.1,δ.property.2.le,hg,hg'⟩
  refine ⟨_,?_,stable_laws μ hp hk (madeDriver δ) hg hg' ht⟩
  intro n
  exact (prm n).version μ .power (hp n) h (hx n) ht

theorem TerminalLaws.consequences {S : Marginal → Prop}
    (h : TerminalLaws Pn X t S) :
    ∃ p : ℕ → Marginal,
      (∀ n, AEMeasurable (X n t) (Pn n) ∧ (Pn n).map (X n t) = (p n).toMeasure) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (q : Marginal),
        StrictMono ψ ∧ S q ∧ Tendsto (fun n => p (φ (ψ n))) atTop (𝓝 q)) ∧
      (∀ q : Marginal, (∀ r, S r → r = q) → Tendsto p atTop (𝓝 q)) ∧
      (∀ q : Marginal, Tendsto p atTop (𝓝 q) → S q) ∧
      ((∀ q r, S q → S r → q = r) → ∃ q : Marginal, S q ∧ Tendsto p atTop (𝓝 q)) := by
  obtain ⟨p,hp,hc⟩ := h
  refine ⟨p,hp,hc.1,hc.2,fun q hq => hc.limit hq,?_⟩
  intro hu
  obtain ⟨_,q,_,hq,_⟩ := hc.1 id strictMono_id
  exact ⟨q,hq,hc.2 q (fun r hr => hu r q hr hq)⟩

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.gaussian_lift_terminal
#print axioms SHEClosed.Actual.Passage.gaussian_lift_terminal
#check @SHEClosed.Actual.Passage.stable_lift_terminal
#print axioms SHEClosed.Actual.Passage.stable_lift_terminal
#check @SHEClosed.Actual.Passage.TerminalLaws.consequences
#print axioms SHEClosed.Actual.Passage.TerminalLaws.consequences
