import L14Increment.ActualMeans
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

set_option maxHeartbeats 200000
open Marked Local16 Group12.Increment Tight.Series
universe v



theorem physical_gap_pair (i : Option Stable.Index)
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) (ν δ : FM) (nv : ν ≠ 0) :
    ∃ w : OrderedWeakPair.{0} i γ ν δ, GapEquation w := by
  obtain ⟨R,Γ,mΓ,Q,q,c,Z,hz,φ,hφ,lim,⟨w⟩⟩ := joint_physical i hg ν δ
  exact ⟨w.pair nv,R.actual_equation hz hφ lim w nv⟩

theorem actual_gap (i : Option Stable.Index)
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) : GapCoupling (orderedAlpha i) γ := by
  apply exact_index.mpr
  intro ν δ nv _ _ _
  exact physical_gap_pair i hg ν δ nv

theorem all_gap (hg : 1/α ≤ γ ∧ γ < 1) : GapCoupling α γ := by
  intro i e ν δ nv _ _ _
  exact physical_gap_pair i (by rw [e]; exact hg) ν δ nv

theorem strict_spectrum (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b :=
  Group12.spectral_and_smoothing_from_gap.{v} ha hg (all_gap hg)

theorem strict_fixed (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{v} (orderedAlpha i) γ (orderedKernel.{v} i hg) ρ H G ∧
      rigidData.{v} i hg ρ H ∧ ∀ b ∈ Ioo (0:ℝ) 1,
        ZoomBridge.Literal.PaperSmoothing (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b :=
  rigid_data_of_gap.{v} i hg (actual_gap i hg)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.physical_gap_pair
#print axioms SHEUnified.L14Increment.actual_gap
#print axioms SHEUnified.L14Increment.all_gap
#print axioms SHEUnified.L14Increment.strict_spectrum
#print axioms SHEUnified.L14Increment.strict_fixed
