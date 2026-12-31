import L14Increment.RecoverOne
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

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

open SHEClosed.Joint SHEClosed.Conditional Tight.Series
variable {φ : ℕ → ℕ} {Z : Ω → Records}

abbrev upperField (Z : Ω → Records) := display (Prod.fst ∘ Prod.fst ∘ Z)
abbrev lowerField (Z : Ω → Records) := display (Prod.fst ∘ Prod.snd ∘ Z)

theorem ordered_measures {X U : Paths.Process Ω}
    (hx : Paths.WeakData P F α (ν+δ) X (upperField Z))
    (hu : Paths.WeakData P F α ν U (lowerField Z))
    (ho : ∀ᵐ ω ∂P, Dominated (Z ω).2.1 (Z ω).1.1) :
    ∀ᵐ ω ∂P, ∀ t, (U t ω : Measure ℝ) ≤ (X t ω : Measure ℝ) := by
  filter_upwards [ho,hu.cadlag,hx.cadlag,Measure.ae_ae_of_ae_prod hu.leftDensity,
    Measure.ae_ae_of_ae_prod hx.leftDensity] with ω order cu cx du dx
  apply dominated_path cu cx
  filter_upwards [du,dx,dominated_display (X:=Prod.fst ∘ Prod.snd ∘ Z)
    (Y:=Prod.fst ∘ Prod.fst ∘ Z) (ω:=ω) order] with s hi hj hs
  exact hi.trans_le ((withDensity_mono (hs.mono fun y hy => ENNReal.coe_le_coe.mpr hy)).trans_eq hj.symm)

variable [F.IsComplete P] [F.IsRightContinuous]

structure RecoveredPair (i : Option Stable.Index) (γ : ℝ) (ν δ : FM) (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
    (Z : Ω → Records) where
  X : Paths.Process Ω
  U : Paths.Process Ω
  upper : orderedWeak i γ P F (ν+δ) X
  lower : orderedWeak i γ P F ν U
  up : Paths.WeakData P F (orderedAlpha i) (ν+δ) X (upperField Z)
  down : Paths.WeakData P F (orderedAlpha i) ν U (lowerField Z)
  adapted : Adapted F (Local16.gapState X U)
  split : ∀ᵐ ω ∂P, ∀ t, X t ω = U t ω + Local16.gapState X U t ω

theorem Rows.recover (R : Rows i hg ν δ) (hφ : StrictMono φ)
    (lim : TendstoInDistribution (fun n => R.record (φ n)) atTop Z (fun _ => law i) P)
    (top : RawRealization P F (Prod.fst ∘ Z)) (low : RawRealization P F (Prod.snd ∘ Z))
    (dx : HasDriver i P F (Prod.fst ∘ Z)) (du : HasDriver i P F (Prod.snd ∘ Z)) :
    Nonempty (RecoveredPair i γ ν δ P F Z) := by
  obtain ⟨X,hX,hx⟩ := recover_one i hg (ν+δ) R.upperDriver hφ
    (lim.continuous_comp continuous_fst) top dx
  obtain ⟨U,hU,hu⟩ := recover_one i hg ν (fun _ => madeDriver (source i)) hφ
    (lim.continuous_comp continuous_snd) low du
  have ho := ordered_measures hx hu (R.ordered_limit hφ lim)
  refine ⟨X,U,hX,hU,hx,hu,Local16.gap_adapted hx.adapted hu.adapted ho,?_⟩
  filter_upwards [ho] with ω hw
  intro t
  rw [add_comm]
  exact Subtype.ext (Measure.sub_add_cancel_of_le (hw t)).symm

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.ordered_measures
#print axioms SHEUnified.L14Increment.Rows.recover
