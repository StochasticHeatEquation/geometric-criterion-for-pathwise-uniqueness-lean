import Unified.Theory15.UnitTest14
import Unified.Local16.UniformClockRootNoise

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14
open Unified.Theory15.AfterCut
open Unified.Tail
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {M N : ℝ≥0 → Ω → V}


open Unified.Local16.ClockRoot (Driver)




def Realizes (d : Driver P F a) (U : ℝ≥0 → Ω → ℝ → V) (M : ℝ≥0 → Ω → V) : Prop :=
  match d with
  | .white W => ∃ (p : Tail.Pred F U) (f : ∀ᵐ ω ∂P, Tail.clock 2 0 1 U ω ≠ ∞),
      Tail.Walsh W (AfterCut.basis 0 1) p f M
  | .marked D => Tail.Jump (AfterCut.basis 0 1) D U 0 1 univ M

def Tests (d : Driver P F a) (H : ℝ≥0 → Ω → ℝ → ℝ) (M : ℝ≥0 → Ω → V) : Prop :=
  match d with
  | .white W => WhiteTests W H M
  | .marked D => MarkedTests D H M

variable {d : Driver P F a} {U U' : ℝ≥0 → Ω → ℝ → V}

def firstC (a : ℝ) := Local16.ClockRoot.factor a * costC

theorem firstC_finite (a : ℝ) : firstC a ≠ ∞ :=
  ENNReal.mul_ne_top (Local16.ClockRoot.factor_fin a) costC_finite

theorem range_index (d : Driver P F a) : 1 < a ∧ a ≤ 2 := by
  cases d with
  | white _ => norm_num
  | @marked δ _ => exact ⟨δ.property.1,δ.property.2.le⟩

theorem realize (d : Driver P F a) (p : Tail.Pred F U)
    (f : ∀ᵐ ω ∂P, Tail.clock a 0 1 U ω ≠ ∞) : ∃ M, Realizes d U M := by
  cases d with
  | white W =>
    obtain ⟨M,j⟩ := Tail.walsh_exists (AfterCut.basis 0 1) W p f
    exact ⟨M,p,f,j⟩
  | marked D => exact Tail.jump_exists (AfterCut.basis 0 1) D p MeasurableSet.univ f

theorem Realizes.adapted (j : Realizes d U M) : Adapted F M := by
  cases d with
  | white W =>
    obtain ⟨_,_,j⟩ := j
    exact j.1
  | marked D => exact j.1

theorem Realizes.unique (j : Realizes d U M) (k : Realizes d U N) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  cases d with
  | white W =>
    obtain ⟨_,_,j⟩ := j
    obtain ⟨_,_,k⟩ := k
    exact j.unique k
  | @marked δ D =>
    change Tail.Jump (AfterCut.basis 0 1) D U 0 1 univ M at j
    exact j.unique k

theorem Realizes.tests (p : Tail.Pred F (input H))
    (f : ∀ᵐ ω ∂P, Tail.clock a 0 1 (input H) ω ≠ ∞)
    (j : Realizes d (input H) M) : Tests d H M := by
  cases d with
  | white W =>
    obtain ⟨_,_,j⟩ := j
    exact white_tests j
  | marked D => exact jump_tests p f j

theorem Realizes.estimate (hp : Tail.Pred F H)
    (j : Realizes d (input H) M) (hG : MeasurableSet[F 0] G) :
    (∫⁻ ω in G, ‖M 1 ω‖ₑ ∂P) ≤ firstC a * ∫⁻ ω in G, charge a H ω ∂P := by
  have ha := zero_lt_one.trans (range_index d).1
  obtain ⟨_,p,h⟩ := inputs hp
  simp_rw [← charge_eq hp ha]
  unfold firstC Local16.ClockRoot.factor
  cases d with
  | white W =>
    obtain ⟨_,_,j⟩ := j
    rw [dite_eq_right (by simp)]
    exact terminal (by norm_num) costC_finite h (j.zero.mono fun _ hw => hw 0 le_rfl)
      (j.gaussian_maximal_clock hG le_rfl)
  | @marked δ D =>
    change Tail.Jump (AfterCut.basis 0 1) D (input H) 0 1 univ M at j
    rw [dite_eq_left δ.property]
    exact terminal ha costC_finite h (j.zero.mono fun _ hw => hw 0 le_rfl)
      (j.moment p MeasurableSet.univ hG le_rfl δ.property.1)

theorem Realizes.integrable (hp : Tail.Pred F H) (j : Realizes d (input H) M)
    (hf : (∫⁻ ω, charge a H ω ∂P) ≠ ∞) : Integrable (M 1) P := by
  have hm : Measurable (M 1) := (j.adapted 1).mono (F.le 1) le_rfl
  refine ⟨hm.aestronglyMeasurable,?_⟩
  have h := j.estimate hp (G:=univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  exact h.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (firstC_finite _) hf))


end Unified.Theory15.UnitNoise14
