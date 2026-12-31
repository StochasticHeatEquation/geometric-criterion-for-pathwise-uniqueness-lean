import Unified.Local16.BiasPrefixActualShift

open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open Unified.Local16 Unified.Couple Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
namespace BiasPrefixScope

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X Y : Paths.Process Ω} {J : ℕ}
    {k a δ C ε : ℝ}

/-- Convert the existing complement estimate to the actual original lower
probability statement. The proof works for outer measure, so it does not
silently assume completeness of the tilted law. -/
theorem good_probability
    (h : Q.real (biasPrefixGood X Y J k a δ C)ᶜ ≤ ε) :
    1-ε ≤ Q.real (biasPrefixGood X Y J k a δ C) := by
  let E := biasPrefixGood X Y J k a δ C
  have hu := measureReal_union_le (μ := Q) E Eᶜ
  rw [Set.union_compl_self] at hu
  have huniv : Q.real (univ : Set Ω) = 1 := by simp
  rw [huniv] at hu
  exact by linarith

/-- Physical domain on the actual mass-biased full-measure event, including
strictly positive mass at every original time and finite normalized profile
moment at every dyadic observation. -/
def PhysicalGood (X Y : Paths.Process Ω) (J : ℕ) (k a δ C : ℝ) : Set Ω :=
  {w | w ∈ biasPrefixGood X Y J k a δ C ∧
    (∀ t ≤ 2, 0 < massDifference X Y w t) ∧
    (∀ i ≤ J, normalized X Y (prefixTime J i) squareTest w ≠ ∞)}

/-- No additional probability loss on intersecting the precisely defined
original good event with all actual physical-value domain conditions. -/
theorem physical_good_complement
    (h : Q.real (biasPrefixGood X Y J k a δ C)ᶜ ≤ ε)
    (hp : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t)
    (hf : ∀ᵐ w ∂Q, ∀ i ≤ J, normalized X Y (prefixTime J i) squareTest w ≠ ∞) :
    Q.real (PhysicalGood X Y J k a δ C)ᶜ ≤ ε := by
  have hs : (PhysicalGood X Y J k a δ C)ᶜ ≤ᵐ[Q] (biasPrefixGood X Y J k a δ C)ᶜ := by
    filter_upwards [hp,hf] with w hw hfin
    intro hbad hgood
    exact hbad ⟨hgood,hw,hfin⟩
  exact (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae hs)).trans h

/-- The finite moments follow on one common AE event for all natural
indices of the finite mesh, from the already verified moment theorem.
No independence or uniform exceptional set over ω is assumed. -/
theorem finite_profile_on_mesh
    (h : ∀ i ≤ J, ∀ᵐ w ∂Q, normalized X Y (prefixTime J i) squareTest w ≠ ∞) :
    ∀ᵐ w ∂Q, ∀ i ≤ J, normalized X Y (prefixTime J i) squareTest w ≠ ∞ := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i ≤ J
  · exact (h i hi).mono fun w hw _ => hw
  · exact ae_of_all _ fun w h' => (hi h').elim

end BiasPrefixScope
end Unified.Local16
