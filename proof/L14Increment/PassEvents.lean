import L14Increment.PastMass
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Passage
variable {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {B : Type} [MeasurableSpace B] [TopologicalSpace B] [TopologicalSpace.MetrizableSpace B]
  [BorelSpace B] [BorelSpace (B × ℝ)]
  {X : ℕ → Ξ → B} {Z : Ω → B} {Y : ℕ → Ξ → ℝ} {W : Ω → ℝ}

def Follows (X : ℕ → Ξ → B) (Z : Ω → B) (Y : ℕ → Ξ → ℝ) (W : Ω → ℝ)
    (Q : Measure Ξ) (P : Measure Ω) : Prop :=
  ∃ G : ℕ → Set Ξ, (∀ n, ∀ᵐ x ∂Q, x ∈ G n) ∧
    ∀ᵐ ω ∂P, ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ x : ℕ → Ξ, (∀ n, x n ∈ G (φ n)) →
      Tendsto (fun n => X (φ n) (x n)) atTop (𝓝 (Z ω)) →
      Tendsto (fun n => Y (φ n) (x n)) atTop (𝓝 (W ω))

variable {U : Type} [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U]
  [MeasurableSpace U] [BorelSpace U] {f : B → U} {V : ℕ → Ξ → ℝ} {W' : Ω → ℝ}

theorem pass_events (lim : TendstoInDistribution X atTop Z (fun _ => Q) P)
    (mx : ∀ n, Measurable (X n)) (mz : Measurable Z) (hf : Continuous f)
    (hy : ∀ n, UnitTest Q (Y n)) (hw : UnitTest P W) (a : Follows X Z Y W Q P)
    (hv : ∀ n, UnitTest Q (V n)) (hw' : UnitTest P W') (b : Follows X Z V W' Q P)
    (e : ∀ᶠ n in atTop, ∀ A : Set U, MeasurableSet A →
      ∫ x in (f ∘ X n) ⁻¹' A, Y n x ∂Q = ∫ x in (f ∘ X n) ⁻¹' A, V n x ∂Q) :
    ∀ S, MeasurableSet[MeasurableSpace.comap (f ∘ Z) inferInstance] S →
      ∫ ω in S, W ω ∂P = ∫ ω in S, W' ω ∂P := by
  obtain ⟨G,hg,ha⟩ := a
  obtain ⟨G',hg',hb⟩ := b
  have l := moving lim (fun n => (hy n).meas) hw.meas G hg ha
  have r := moving lim (fun n => (hv n).meas) hw'.meas G' hg' hb
  rintro _ ⟨A,hA,rfl⟩
  refine (hw.test_iff hw' (hf.measurable.comp mz)).mp ?_ A hA
  intro g
  apply tendsto_nhds_unique (tested l (fun n => (hy n).range) hw.range hf g)
  refine (tested r (fun n => (hv n).range) hw'.range hf g).congr' ?_
  filter_upwards [e] with n he
  exact ((hy n).test_iff (hv n) (hf.measurable.comp (mx n)) |>.mpr he) g |>.symm

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.Follows
#print axioms SHEUnified.L14Increment.Passage.pass_events
