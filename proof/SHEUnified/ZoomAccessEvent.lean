import SHEUnified.ZoomAccessTheorem
import SHEUnified.ZoomTestEvent

/-! The lower bound is for the same actual kernel at every delay.  The
target event is open for weak convergence and measurable for the kernel. -/
open MeasureTheory ProbabilityTheory Set Unified
open Unified.Local17.Physical
open scoped NNReal ENNReal

namespace SHEUnified.ZoomAccess
universe u v w

theorem actual_same {K J : Law} {α γ : ℝ}
    (hK : actualLaw.{v} K α γ) (hJ : actualLaw.{w} J α γ) : K = J := by
  rcases hK with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · rcases hJ with ⟨_,_,rfl,_⟩ | ⟨a,_,e,_,_⟩
    · exact Theory15.white_universe.{v,w} hg
    · exact (a.property.2.ne e.symm).elim
  · rcases hJ with ⟨_,e,_,_⟩ | ⟨a',_,e,rfl,_⟩
    · exact (a.property.2.ne e).elim
    · obtain rfl : a = a' := Subtype.ext e
      exact Theory15.jump_universe.{v,w} (b := a) hg

theorem actual_range {K : Law} {α γ : ℝ} (hK : actualLaw.{v} K α γ) :
    (1 < α ∧ α ≤ 2) ∧ (1 / α ≤ γ ∧ γ < 1) := by
  rcases hK with ⟨hg,rfl,_,_⟩ | ⟨a,hg,rfl,_,_⟩
  · exact ⟨⟨by norm_num, le_rfl⟩, hg⟩
  · exact ⟨⟨a.property.1, a.property.2.le⟩, hg⟩

/-- The basic neighbourhood form of zoom-access, with a common probability
for all starts and a separate tolerance for each signed test. -/
theorem zoom_access_event {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ)
    {b L : ℝ} (hb : b ∈ Ioo (0:ℝ) (1/16)) (hL : 0 < L) (ne : (Local18.box L).Nonempty)
    (π : FM) (hπ : π ≠ 0) {ι : Type u} [Finite ι] (g : ι → ℝ → ℝ)
    (ht : ∀ i, Gaussian.IsTest (g i))
    (ε : ℝ) (he : 0 < ε) (δ : ι → ℝ) (hd : ∀ i, 0 < δ i) :
    let O : Set FM := {η | |Local18.moment η 128 - Local18.moment π 128| < ε ∧
      ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i}
    let Q := full K (powerIndex α γ) b
    π ∈ O ∧ IsOpen O ∧ MeasurableSet O ∧
    @Measurable FM ℝ (borel FM) inferInstance (fun μ => (Q μ).real O) ∧
    (0 < ⨅ μ : ↥(Local18.box L), (Q μ.val).real O) ∧
    ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ Local18.box L, ENNReal.ofReal p ≤ Q μ O := by
  intro O Q
  obtain ⟨hp, ho, hm, hrow⟩ := test_event K (powerIndex α γ) b π g ht ε he δ hd
  refine ⟨hp, ho, hm, hrow, ?_⟩
  obtain ⟨ha, hg⟩ := actual_range actual
  obtain ⟨J, hJ, low⟩ := zoom_access_power.{u} ha hg
  have eq : K = J := actual_same.{v,0} actual hJ
  subst J
  let f := fun μ : ↥(Local18.box L) => (Q μ.val).real O
  have pos : 0 < ⨅ μ, f μ := low b hb L hL ne π hπ g ht ε he δ hd O (fun _ h => h)
  refine ⟨pos, ⨅ μ, f μ, pos, ?_⟩
  have bounded : BddBelow (range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ,rfl⟩
    exact measureReal_nonneg
  intro μ hμ
  exact ENNReal.ofReal_le_of_le_toReal (ciInf_le bounded (⟨μ,hμ⟩ : ↥(Local18.box L)))

end SHEUnified.ZoomAccess
