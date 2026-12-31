import OB28LocalBayes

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

def pairGap (μ ν : FiniteMeasure ℝ) := (μ.mass : ℝ) - ν.mass

def readStep (f : Strong.Reader E) (h : ℝ≥0) (K d : ℝ)
    (q : (FiniteMeasure ℝ × FiniteMeasure ℝ) × E) : ℝ :=
  let a := pairGap q.1.1 q.1.2 / d
  let z := pairGap ((f (q.1.1,q.2)).val h) ((f (q.1.2,q.2)).val h) / d
  z * clippedLog K a z

theorem readStep_meas (mf : Measurable f) (h : ℝ≥0) (K d : ℝ) :
    Measurable (readStep f h K d) := by
  let Q := (FiniteMeasure ℝ × FiniteMeasure ℝ) × E
  have m1 : Measurable (fun q : Q => (f (q.1.1,q.2)).val h) :=
    (measurable_pi_apply h).comp (measurable_subtypeVal.comp
      (mf.comp (measurable_fst.fst.prodMk measurable_snd)))
  have m2 : Measurable (fun q : Q => (f (q.1.2,q.2)).val h) :=
    (measurable_pi_apply h).comp (measurable_subtypeVal.comp
      (mf.comp (measurable_fst.snd.prodMk measurable_snd)))
  have ma : Measurable (fun q : Q => pairGap q.1.1 q.1.2 / d) :=
    ((mass_meas.comp measurable_fst.fst).sub (mass_meas.comp measurable_fst.snd)).div_const _
  have mz := ((mass_meas.comp m1).sub (mass_meas.comp m2)).div_const d
  exact mz.mul (Measurable.ite (ma (measurableSet_singleton 0)) measurable_const
    (measurable_const.min (mz.div ma).log))

/-- Both endpoints use the same future record N, even when conditioning on the
entire old filtration. The integrability needed is L¹ under the biased law. -/
theorem reader_step (r : Readers D b γ s ρ f R N)
    (x : SchemePath D b.scheme γ μ X u) (y : SchemePath D b.scheme γ ν Y v)
    (l : Likelihood P F X Y d) (hk : 1 ≤ K) (hs : s ≤ t) (ht : t ≤ 2) :
    let Q := massLaw P X Y d
    ∀ᵐ w ∂Q, ratioTwo X Y d s w * Q[inc K X Y d s t | F s] w =
      ∫ a, readStep f (t-s) K d ((X s w,Y s w),a) ∂ρ := by
  intro Q
  haveI : IsProbabilityMeasure Q := l.prob
  have hi : Integrable (inc K X Y d s t) Q := (l.inc_second hs ht hk).1.integrable (by norm_num)
  let Z := fun w => (X s w,Y s w)
  have mz : Measurable[F s] Z := ((weak_data (d:=D) (b:=b.scheme) x).adapted s).prodMk
    ((weak_data (d:=D) (b:=b.scheme) y).adapted s)
  have he : (fun w => ratioTwo X Y d t w * inc K X Y d s t w) =ᵐ[P]
      fun w => readStep f (t-s) K d (Z w,N w) := by
    filter_upwards [r.restart x,r.restart y] with w h1 h2
    have hx := h1 (t-s)
    have hy := h2 (t-s)
    rw [add_tsub_cancel_of_le hs] at hx hy
    simp only [inc,ratioTwo,min_eq_left ht,min_eq_left (hs.trans ht),ratio,
      massDifference,hx,hy,readStep,Z,pairGap]
  have hm := l.inc_meas hs K
  have hc := (l.read_bias hs ht hm hi).trans
    ((condExp_congr_ae (m:=F s) he).trans
      (after_integral (F.le s) mz r.future r.past (readStep_meas r.measurable _ _ _)
        ((l.integrable_read ht hm hi).congr he)))
  exact (withDensity_absolutelyContinuous P _).ae_le hc

end SHEUnified.DC30
end
#check SHEUnified.DC30.readStep_meas
#print axioms SHEUnified.DC30.readStep_meas
#check SHEUnified.DC30.reader_step
#print axioms SHEUnified.DC30.reader_step
