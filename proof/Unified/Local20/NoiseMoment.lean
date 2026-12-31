import Unified.Local20.MeasurableAtom
import Unified.TailWhite
import Unified.TailJump
import SheTheorem.PredictableRead

/-!
The q = 1 input of weighted-noise-kernel.tex (25b7dffd) for the
two specified drivers. The mark set is univ for the stable integral.
All set integrals here are with respect to the original probability.
-/

open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

def readField (H : Ω → Field) (t : ℝ≥0) (ω : Ω) (z : ℝ) := H ω (t,z)

def driver (H : Ω → Field) (t : ℝ≥0) (ω : Ω) (z : ℝ) := emission (H ω) (t,z)

theorem driver_pred {H : Ω → Field} (h : Tail.Pred F (readField H)) :
    Tail.Pred F (driver H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst)
  have hs : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => readField H p.1.1 p.1.2 p.2) := h
  exact hs.smul (measurable_atom.comp (ht.prodMk measurable_snd))

omit m in
theorem driver_clock {H : Ω → Field} {ω : Ω} (hm : Measurable (H ω)) (a : ℝ) :
    Tail.clock a 0 1 (driver H) ω ^ (1/a) = eLpNorm' (emission (H ω)) a slab := by
  rw [emission_clock hm, Tail.clock, NNReal.coe_zero, NNReal.coe_one]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [driver, Real.coe_toNNReal _ hs.1.le]

theorem driver_clock_finite {H : Ω → Field} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ ω ∂P, Measurable (H ω) ∧ eLpNorm' (decay • (weight • H ω)) a slab < ∞) :
    ∀ᵐ ω ∂P, Tail.clock a 0 1 (driver H) ω ≠ ∞ := by
  filter_upwards [h] with ω hw
  have hb := (clock_decay ha (H ω)).trans_lt
    (ENNReal.mul_lt_top (by finiteness) hw.2)
  rw [← driver_clock hw.1 a] at hb
  intro ht
  rw [ht, ENNReal.top_rpow_of_pos (by positivity)] at hb
  exact lt_irrefl _ hb

/-- Terminal first moment on every event known at the start. -/
def Moment (P : Measure Ω) (m₀ : MeasurableSpace Ω) (a k : ℝ)
    (H : Ω → Field) (Y : Ω → Hilbert) : Prop :=
  ∀ G : Set Ω, MeasurableSet[m₀] G →
    (∫⁻ ω in G, ‖Y ω‖ₑ ∂P) ≤ ENNReal.ofReal k * ∫⁻ ω in G, eLpNorm' (emission (H ω)) a slab ∂P

variable {H : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}

private theorem to_moment [IsProbabilityMeasure P] {a k : ℝ} (hm : ∀ᵐ ω ∂P, Measurable (H ω))
    (hz : ∀ᵐ ω ∂P, ∀ s ≤ (0:ℝ≥0), M s ω = 0)
    (he : ∀ G : Set Ω, MeasurableSet[F 0] G →
      (∫⁻ ω in G, Tail.maximum 0 1 M ω ∂P) ≤ ENNReal.ofReal k *
        ∫⁻ ω in G, Tail.clock a 0 1 (driver H) ω ^ (1/a) ∂P) :
    Moment P (F 0) a k H (M 1) := by
  intro G hG
  have hb : ∀ᵐ ω ∂P.restrict G, ‖M 1 ω‖ₑ ≤ Tail.maximum 0 1 M ω := by
    filter_upwards [ae_restrict_of_ae (Tail.maximum_eq hz 1)] with ω hw
    rw [hw]
    exact le_iSup₂_of_le 1 le_rfl le_rfl
  refine (lintegral_mono_ae hb).trans ((he G hG).trans_eq ?_)
  congr 1
  exact lintegral_congr_ae ((ae_restrict_of_ae hm).mono fun _ hw => driver_clock hw a)

variable {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem walsh_moment {W : WhiteNoise P F} {h : Tail.Pred F (driver H)}
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver H) ω ≠ ∞}
    (j : Tail.Walsh W b h hf M) (hm : ∀ᵐ ω ∂P, Measurable (H ω)) :
    Moment P (F 0) 2 (Tail.gaussConst 1) H (M 1) := by
  refine to_moment (F := F) hm j.zero fun G hG => ?_
  simpa only [ENNReal.rpow_one] using j.gaussian_maximal_clock hG (q := 1) le_rfl

def stableCost (a : Stable.Index) :=
  Tail.stableConst (Stable.finiteConstant a).toReal a.val 1

theorem jump_moment_set {A : Set Stable.Point} (hA : MeasurableSet A) {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (j : Tail.Jump b D (driver H) 0 1 A M) (h : Tail.Pred F (readField H))
    (hm : ∀ᵐ ω ∂P, Measurable (H ω)) :
    Moment P (F 0) a.val (stableCost a) H (M 1) := by
  refine to_moment (F := F) hm j.zero fun G hG => ?_
  simpa only [ENNReal.rpow_one, stableCost] using
    j.moment (driver_pred h) hA hG (q := 1) le_rfl a.property.1

theorem jump_moment {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (j : Tail.Jump b D (driver H) 0 1 univ M) (h : Tail.Pred F (readField H))
    (hm : ∀ᵐ ω ∂P, Measurable (H ω)) :
    Moment P (F 0) a.val (stableCost a) H (M 1) :=
  jump_moment_set MeasurableSet.univ j h hm

end Unified.Local20

#print axioms Unified.Local20.driver_clock_finite
#print axioms Unified.Local20.walsh_moment
#print axioms Unified.Local20.jump_moment
#print axioms Unified.Local20.jump_moment_set
