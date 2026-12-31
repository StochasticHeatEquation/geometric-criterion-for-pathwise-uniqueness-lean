import DS5R20Detection
import Unified.L15Boundary.SelectSpectrum

/-! The return assumption below is the two-sided estimate from one physical
solution started at the unit atom. The return, boundary exponent, spectral
witness, rows and detection use the same exponent and fixed ordered kernel. -/
open Unified
open Unified.Local17.Physical (orderedAlpha orderedKernel powerIndex)
open SHEUnified.BoundaryFive
noncomputable section
namespace DS5.RealRows.Front.Actual
universe v u
variable {γ τ : ℝ}

theorem literal_bundle (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : SomeReturn.{v} (orderedAlpha i) γ τ) :
    ∃ H G, SHEUnified.Group12.PaperWitness.{0} (orderedAlpha i) γ
        (orderedKernel.{0} i hg) τ H G ∧
      ManyLog.Return.{0} (orderedAlpha i) γ τ ∧
      BoundaryExponent.{u} (orderedAlpha i) γ τ ∧
      Supply γ τ i ∧
      (powerIndex (orderedAlpha i) γ + τ < 1 →
        ShapeAt (orderedAlpha i) γ → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ + τ < 1 →
        L29Shape.DualStatement → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ + τ < 1 →
        powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2)-1/2 → Goal γ i) := by
  obtain ⟨ρ,H,G,p,_,_,rows,sh,du,lo⟩ := physical i hg
  have ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2 :=
    ⟨(ordered_ok (i:=i) hg).1,(ordered_ok (i:=i) hg).2.elim le_of_lt le_of_eq⟩
  let w : Selected (orderedAlpha i) γ := ⟨orderedKernel.{0} i hg,ρ,H,G,p⟩
  have e : τ = ρ := w.equal_return ha hg ret
  subst τ
  exact ⟨H,G,p,Gain37.paper_return p,(w.conclusions ha hg).dimension,rows,sh,du,lo⟩

theorem detect_literal (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : SomeReturn.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (high : Real.sqrt (3/2)-1/2 < powerIndex (orderedAlpha i) γ →
      L29Shape.ShapeStatement (orderedAlpha i) (orderedAlpha i*γ)) : Goal γ i := by
  obtain ⟨_,_,_,_,_,_,sh,_,_⟩ := literal_bundle.{v,0} i hg ret
  exact sh hr high

theorem detect_literal_low (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : SomeReturn.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (low : powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2)-1/2) : Goal γ i := by
  obtain ⟨_,_,_,_,_,_,_,_,lo⟩ := literal_bundle.{v,0} i hg ret
  exact lo hr low

theorem detect_literal_dual (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : SomeReturn.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (high : Real.sqrt (3/2)-1/2 < powerIndex (orderedAlpha i) γ →
      L29Shape.DualStatement) : Goal γ i := by
  obtain ⟨_,_,_,_,_,_,_,du,lo⟩ := literal_bundle.{v,0} i hg ret
  rcases le_or_gt (powerIndex (orderedAlpha i) γ) (Real.sqrt (3/2)-1/2) with l | h
  · exact lo hr l
  · exact du hr (high h)

end DS5.RealRows.Front.Actual
