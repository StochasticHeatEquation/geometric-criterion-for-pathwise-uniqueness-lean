import Unified.DotTakeover.ClosedWindowPhysical
import L07Terminal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.Local16 DotIntegrals.Regularization
open Unified.Local16.Strong (Fixed)
open Unified.DotTakeover.ClosedWindow
open G23.JointLaw (white_meas)
open Group17.StableArray (fullArray_meas_filtered)
open scoped NNReal ENNReal

namespace Unified.DotTakeover.Zoom
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

/-- A single coordinate in the joint regularization limit. Both the
    starting law and the driving probability space may vary with n. -/
theorem white_marginal {γ ρ : ℝ} (ha : RootAux.Admissible 2 γ) (hρ : ρ < 1) :
    WhiteTerminalLimit γ (1-ρ).toNNReal := by
  intro b hξ μn μ init Q hQ
  choose S W X u sol eq using fun n => (hQ n).2
  let r : ℕ → Family.{0} 1 := fun n => ⟨S n,fun _ => X n,fun _ => u n⟩
  have reg : (config ha).Regime (fun n => (b n).scheme) .power :=
    .exhausting (fun n => (b n).ξ) (fun n => (b n).pos) (fun n => (b n).A)
      (fun n => (b n).interval) (fun n => (b n).bounded) (fun n => (b n).full) hξ
      (fun R _ => Eventually.of_forall fun n => by
        rw [(b n).full rfl]
        exact subset_univ _)
  obtain ⟨φ,S₀,B,v,Z,hφ,hz,ht⟩ := L07_terminal_white
    (r:=r) (ν:=fun n _ => μn n) (μ:=fun _ => μ) ha reg (fun _ => init) W
    (fun n _ => sol n) 0 hρ
  refine ⟨φ,S₀.P.toProbabilityMeasure.map (Z 0 (1-ρ).toNNReal),hφ,
    ⟨S₀,B,Z 0,v 0,⟨⟨ha.power,ha.sub⟩,(hz 0).choose,(hz 0).choose_spec⟩,rfl⟩,?_⟩
  have he (n) : terminal (1-ρ).toNNReal (Q n) =
      (S n).P.toProbabilityMeasure.map (X n (1-ρ).toNNReal) := by
    rw [eq n]
    exact terminal_original (sol n).choose (white_meas (W n)) _
  simp_rw [he]
  exact ht.tendsto

theorem marked_marginal {δ : Stable.Index} {γ ρ : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hρ : ρ < 1) :
    MarkedTerminalLimit δ γ (1-ρ).toNNReal := by
  intro b hξ exhaust μn μ init Q hQ
  choose S W X u sol eq using fun n => (hQ n).2
  let r : ℕ → Family.{0} 1 := fun n => ⟨S n,fun _ => X n,fun _ => u n⟩
  have reg : (config ha).Regime (fun n => (b n).scheme) .power :=
    .exhausting (fun n => (b n).ξ) (fun n => (b n).pos) (fun n => (b n).A)
      (fun n => (b n).interval) (fun n => (b n).bounded) (fun n => (b n).full) hξ
      (fun R _ => exhaust (-R) R)
  obtain ⟨φ,S₀,B,v,Z,hφ,hz,ht⟩ := L07_terminal_jump
    (r:=r) (ν:=fun n _ => μn n) (μ:=fun _ => μ) ha reg (fun _ => init) W
    (fun n _ => sol n) 0 hρ
  refine ⟨φ,S₀.P.toProbabilityMeasure.map (Z 0 (1-ρ).toNNReal),hφ,
    ⟨S₀,B,Z 0,v 0,⟨⟨ha.power,ha.sub⟩,(hz 0).choose,(hz 0).choose_spec⟩,rfl⟩,?_⟩
  have he (n) : terminal (1-ρ).toNNReal (Q n) =
      (S n).P.toProbabilityMeasure.map (X n (1-ρ).toNNReal) := by
    rw [eq n]
    exact terminal_original (sol n).choose (fullArray_meas_filtered (W n) .all) _
  simp_rw [he]
  exact ht.tendsto

end Unified.DotTakeover.Zoom
