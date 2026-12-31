import OB28LocalReader

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.TerminalInterval
variable {X Y : Paths.Process Ω} {d K : ℝ} {s t : ℝ≥0}

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {f : Strong.Reader E} {R N : Ω → E} {D : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}

def gainPay (K m z : ℝ) : ℝ := (z/m) * min K (Real.log (z/m))

theorem gainPay_meas (K m : ℝ) : Measurable (gainPay K m) := by
  unfold gainPay
  fun_prop

theorem gainPay_scale {m : ℝ} (hm : 0 < m) (hd : 0 < d) (K z : ℝ) :
    z/d * clippedLog K (m/d) (z/d) = m/d * gainPay K m z := by
  have e : z/d/(m/d) = z/m := by field_simp
  rw [clippedLog,ite_eq_right (div_pos hm hd).ne',e,gainPay,← mul_assoc]
  congr 1
  field_simp

omit [IsProbabilityMeasure ρ] in
theorem readStep_integral (r : Readers D b γ s ρ f R N)
    (h : ℝ≥0) (hd : 0 < d) (hm : 0 < pairGap μ ν) (K : ℝ) :
    let X' := Strong.track (Strong.onInput f μ R)
    let Y' := Strong.track (Strong.onInput f ν R)
    (∫ a, readStep f h K d ((μ,ν),a) ∂ρ) =
      (pairGap μ ν / d) * ∫ w, gainPay K (pairGap μ ν) (massDifference X' Y' w h) ∂P := by
  intro X' Y'
  have mg : Measurable (fun a => readStep f h K d ((μ,ν),a)) :=
    (readStep_meas r.measurable _ _ _).comp (measurable_const.prodMk measurable_id)
  rw [← r.base.map_eq,integral_map r.base.measurable.aemeasurable mg.aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w =>
    gainPay_scale hm hd K (massDifference X' Y' w h))

/-- Disintegrate a biased log increment into ordinary, deterministic starts
of the actual same-driver pair. Only positive mass at the cut is needed. -/
theorem deterministic_read (r : Readers D b γ s ρ f R N)
    (x : SchemePath D b.scheme γ μ X u) (y : SchemePath D b.scheme γ ν Y v)
    (l : Likelihood P F X Y d) (hd : 0 < d) (hk : 1 ≤ K) (hs : s ≤ t) (ht : t ≤ 2) :
    let Q := massLaw P X Y d
    ∀ᵐ w ∂Q, 0 < massDifference X Y w s →
      ∃ (U V : Paths.Process Ω) (p q : Paths.Field Ω),
        SchemePath D b.scheme γ (X s w) U p ∧ SchemePath D b.scheme γ (Y s w) V q ∧
        Q[inc K X Y d s t | F s] w =
          ∫ a, gainPay K (massDifference X Y w s) (massDifference U V a (t-s)) ∂P := by
  intro Q
  filter_upwards [reader_step r x y l hk hs ht] with w hw hm
  obtain ⟨p,hp⟩ := r.actual (X s w)
  obtain ⟨q,hq⟩ := r.actual (Y s w)
  refine ⟨_,_,p,q,hp,hq,?_⟩
  change 0 < pairGap (X s w) (Y s w) at hm
  rw [ratioTwo,min_eq_left (hs.trans ht)] at hw
  exact mul_left_cancel₀ (div_pos hm hd).ne'
    (hw.trans (readStep_integral r _ hd hm K))

end SHEUnified.DC30
end
#check SHEUnified.DC30.gainPay_meas
#print axioms SHEUnified.DC30.gainPay_meas
#check SHEUnified.DC30.gainPay_scale
#print axioms SHEUnified.DC30.gainPay_scale
#check SHEUnified.DC30.readStep_integral
#print axioms SHEUnified.DC30.readStep_integral
#check SHEUnified.DC30.deterministic_read
#print axioms SHEUnified.DC30.deterministic_read
