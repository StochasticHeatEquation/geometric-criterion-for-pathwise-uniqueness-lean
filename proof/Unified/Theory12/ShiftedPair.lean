import Unified.Theory12.SignalPair

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
  {S : Finset ℤ} {l : ℝ} {T : ℝ≥0} {A : S → Set ℝ} {e : S → ℝ}
  {b : ℝ → ℝ} {h : S → ℝ≥0 → ℝ} {L : ℝ≥0}
  {U V M N : ℝ≥0 → Ω → S → ℝ}

/-- A given solution up to T. Coordinate noises need only be local
Walsh primitives. The deterministic shift is integrated in physical time. -/
structure ShiftedGrid (W : WhiteNoise P F) (l : ℝ) (T : ℝ≥0)
    (A : S → Set ℝ) (e : S → ℝ) (b : ℝ → ℝ) (h : S → ℝ≥0 → ℝ)
    (U M : ℝ≥0 → Ω → S → ℝ) : Prop where
  adapted : ∀ i, Adapted F (fun t ω => U t ω i)
  cont : ∀ ω i, Continuous (fun t => U t ω i)
  localNoise : ∀ i, SiteNoise W (A i) l (e i) b (fun t ω => U t ω i) (fun t ω => M t ω i)
  integral : ∀ᵐ ω ∂P, HeatPath l T (U 0 ω) (fun t => U t ω) (fun t => M t ω)
    (pushPath h e b (fun t => U t ω))

theorem shift_order_rules (rule : GridStopRule W) (sq : SquareRule P F)
    (hl : 0 < l) (hA : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) ≠ ⊤)
    (he : ∀ i, 0 ≤ e i) (hb : ∀ r, 0 ≤ b r) (hL : LipschitzWith L b)
    (hh : ∀ i t, 0 ≤ h i t) (hm : ∀ i, Measurable (h i)) (hd : ∀ i, ∃ C, ∀ t, h i t ≤ C)
    (hu : ShiftedGrid W l T A e b 0 U M) (hv : ShiftedGrid W l T A e b h V N)
    (hz : ∀ᵐ ω ∂P, ∀ i, U 0 ω i ≤ V 0 ω i) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, U t ω i ≤ V t ω i := by
  have hp (i) := paired_signal (hA i) (hf i) hL (hu.adapted i) (hv.adapted i)
    (fun ω => hu.cont ω i) (fun ω => hv.cont ω i) (hu.localNoise i) (hv.localNoise i)
  have hi : ∀ᵐ ω ∂P, StepBound l T (fun i s => U s ω i - V s ω i)
      (fun i s => M s ω i) (fun i s => N s ω i) := by
    filter_upwards [hu.integral,hv.integral] with ω ha hc
    have ha' : HeatPath l T (U 0 ω) (fun t => U t ω) (fun t => M t ω) 0 := by
      simpa [show pushPath (0 : S → ℝ≥0 → ℝ) e b (fun t => U t ω) = 0 by
        ext t i
        simp [pushPath,pushTerm]] using ha
    exact heat_step hl (hu.cont ω) (hv.cont ω) ha' hc
      (push_mono hh hm hd he hb hL.continuous (hv.cont ω))
  have ho := band_order rule sq hl hp hi (hz.mono fun _ hw i => sub_nonpos.mpr (hw i))
  exact ho.mono fun ω hw t ht i => sub_nonpos.mp (hw t ht i)

theorem shift_order (hl : 0 < l) (hA : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, volume (A i) ≠ ⊤) (he : ∀ i, 0 ≤ e i) (hb : ∀ r, 0 ≤ b r)
    (hL : LipschitzWith L b) (hh : ∀ i t, 0 ≤ h i t) (hm : ∀ i, Measurable (h i))
    (hd : ∀ i, ∃ C, ∀ t, h i t ≤ C)
    (hu : ShiftedGrid W l T A e b 0 U M) (hv : ShiftedGrid W l T A e b h V N)
    (hz : ∀ᵐ ω ∂P, ∀ i, U 0 ω i ≤ V 0 ω i) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, U t ω i ≤ V t ω i :=
  shift_order_rules (base_rule W) (square_rule P F) hl hA hf he hb hL hh hm hd hu hv hz

/-- One event for the entire positive half-line. -/
theorem shift_order_all (hl : 0 < l) (hA : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, volume (A i) ≠ ⊤) (he : ∀ i, 0 ≤ e i) (hb : ∀ r, 0 ≤ b r)
    (hL : LipschitzWith L b) (hh : ∀ i t, 0 ≤ h i t) (hm : ∀ i, Measurable (h i))
    (hd : ∀ i, ∃ C, ∀ t, h i t ≤ C)
    (hu : ∀ T, ShiftedGrid W l T A e b 0 U M) (hv : ∀ T, ShiftedGrid W l T A e b h V N)
    (hz : ∀ᵐ ω ∂P, ∀ i, U 0 ω i ≤ V 0 ω i) :
    ∀ᵐ ω ∂P, ∀ t i, U t ω i ≤ V t ω i := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
    shift_order hl hA hf he hb hL hh hm hd (hu n) (hv n) hz)] with ω hw
  intro t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hw n t hn

end Unified.Theory12
