import SHEUnified.JumpAccess
import SHEUnified.WhiteAccess
import SHEUnified.WhiteControl
import Unified.Local17.Realization
import Unified.Local17.WeakWitness

/-! Candidate v8 zoom-access. The only process input is the original
power law with nonzero starts, including its canonical choice of kernel.
The finite family may be empty. Heat and test tolerances are independent. -/
open MeasureTheory ProbabilityTheory Set Unified
open Unified.Local17.Physical Unified.Shift
open scoped NNReal ENNReal

namespace SHEUnified.ZoomAccess
universe u v

theorem white_each_actual {γ : ℝ} (hg : 1/2 ≤ γ ∧ γ < 1) :
    ∀ b ∈ Local18.delays,
      Local17.Physical.zoomAccess (whiteKernel.{v} hg) (powerIndex 2 γ) b := by
  exact white_each.{v} hg (SHEUnified.WhiteControl.whiteControl hg)

theorem actual_each {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) :
    ∀ b ∈ Ioo (0:ℝ) (1/16), Local17.Physical.zoomAccess K (powerIndex α γ) b := by
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · exact white_each_actual.{v} hg
  · exact jump_each.{v} a hg

theorem actual_markov {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) :
    ∀ t, IsMarkovKernel (K t) := by
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩ <;> intro t <;> infer_instance

theorem actual_reach {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) :
    Local18.targetReach K (fun b => Local17.Physical.focus b (powerIndex α γ) 0) := by
  letI : ∀ t, IsMarkovKernel (K t) := actual_markov actual
  exact reachOfAccess (actual_each actual)

theorem zoom_access {K : Law} {α γ b L : ℝ} (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hL : 0 < L) (ne : (Local18.box L).Nonempty)
    (π : FM) (hπ : π ≠ 0) {m : ℕ} (g : Fin m → ℝ → ℝ)
    (ht : ∀ i, Gaussian.IsTest (g i))
    (ε : ℝ) (he : 0 < ε) (δ : Fin m → ℝ) (hd : ∀ i, 0 < δ i) :
    0 < ⨅ μ : ↥(Local18.box L), (full K (powerIndex α γ) b μ.val).real
      {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
        ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i} := by
  letI : ∀ t, IsMarkovKernel (K t) := actual_markov actual
  simp only [full, Kernel.map_apply _ (focus_meas _ _ _)]
  exact finiteTestInfimum (actual_each actual b hb) hL ne π hπ g ht ε he δ hd

theorem zoom_access_of_subset {K : Law} {α γ b L : ℝ} (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hL : 0 < L) (ne : (Local18.box L).Nonempty)
    (π : FM) (hπ : π ≠ 0) {m : ℕ} (g : Fin m → ℝ → ℝ)
    (ht : ∀ i, Gaussian.IsTest (g i))
    (ε : ℝ) (he : 0 < ε) (δ : Fin m → ℝ) (hd : ∀ i, 0 < δ i)
    (O : Set FM) (sub : {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
        ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i} ⊆ O) :
    0 < ⨅ μ : ↥(Local18.box L), (full K (powerIndex α γ) b μ.val).real O := by
  letI : ∀ t, IsMarkovKernel (K t) := actual_markov actual
  letI : Nonempty ↥(Local18.box L) := ne.to_subtype
  let E : Set FM := {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
        ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i}
  let f := fun μ : ↥(Local18.box L) => (full K (powerIndex α γ) b μ.val).real E
  have lower : BddBelow (range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨μ,rfl⟩
    exact measureReal_nonneg
  refine (zoom_access actual hb hL ne π hπ g ht ε he δ hd).trans_le (le_ciInf fun μ => ?_)
  refine (ciInf_le lower μ).trans ?_
  show (full K _ b μ.val).real E ≤ _
  rw [full, Kernel.map_apply _ (focus_meas _ _ _)]
  exact measureReal_mono sub

/-- One kernel before every delay, starting box, target and finite family.
The index type can be empty. The neighbourhood may contain the given basic set. -/
theorem zoom_access_power {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1 / α ≤ γ ∧ γ < 1) :
    ∃ K : Law, actualLaw.{0} K α γ ∧
      ∀ b ∈ Ioo (0:ℝ) (1/16), ∀ L : ℝ, 0 < L → (Local18.box L).Nonempty →
      ∀ π : FM, π ≠ 0 → ∀ {ι : Type u} [Finite ι] (g : ι → ℝ → ℝ),
      (∀ i, Gaussian.IsTest (g i)) →
      ∀ ε : ℝ, 0 < ε → ∀ δ : ι → ℝ, (∀ i, 0 < δ i) →
      ∀ O : Set FM, {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
        ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i} ⊆ O →
      0 < ⨅ μ : ↥(Local18.box L), (full K (powerIndex α γ) b μ.val).real O := by
  obtain ⟨K, actual⟩ : ∃ K : Law, actualLaw.{0} K α γ := by
    rcases eq_or_lt_of_le ha.2 with rfl | h
    · exact ⟨whiteKernel.{0} hg, white_actual_zero_universe hg⟩
    · let a : Stable.Index := ⟨α, ha.1, h⟩
      exact ⟨jumpKernel.{0} (b := a) hg, jump_actual_zero_universe (a := a) hg⟩
  refine ⟨K, actual, ?_⟩
  intro b hb L hL ne π hπ ι hι g ht ε he δ hd O sub
  letI := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine zoom_access_of_subset actual hb hL ne π hπ (fun j => g (e.symm j))
    (fun j => ht (e.symm j)) ε he (fun j => δ (e.symm j)) (fun j => hd (e.symm j)) O ?_
  intro η hη
  refine sub ⟨hη.1, fun i => ?_⟩
  simpa only [e.symm_apply_apply] using hη.2 (e i)

end SHEUnified.ZoomAccess
