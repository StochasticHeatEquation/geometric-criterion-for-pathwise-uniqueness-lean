import Group07.Original

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight RealInnerProductSpace

variable {a γ t : ℝ} {δ : Index} {C : ℝ≥0∞}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)}


variable [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]

/-- Only the weak mean on one enclosing strip is used. -/
theorem driver_heat_mean (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (driver : DriverForm Pn Fn μ γ u a b) : FieldMean Pn μ t u := by
  obtain ⟨T,hT⟩ := exists_nat_gt t
  have hpos : 0 < T := by exact_mod_cast ht.trans_lt hT
  have hsub : box t ≤ Clock.spaceTime T := by
    rw [strip_box]
    unfold box
    exact Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT.le) le_rfl) le_rfl
  intro n hn
  have hk : 0 < n := by omega
  apply ae_mono hsub
  apply expected_mean μ hk T (hp n hn) (path_rep (hv n hn))
  cases driver with
  | @Truncated δ b' D hs =>
    apply mild_expected (D n hn) (truncated δ hk) μ b' hk h (hp n hn)
    apply mild_of_finite _ _ _ _ _ (hp n hn)
    rw [truncated_intensity]
    exact hs n hn T hpos
  | @Atomic δ b' D hs =>
    apply mild_expected (D n hn) (atomic δ hk) μ b' hk h (hp n hn)
    apply mild_of_finite _ _ _ _ _ (hp n hn)
    rw [atomic_intensity]
    exact hs n hn T hpos
  | @Direct b' N hs =>
    obtain ⟨_,_,hx,_⟩ := direct_limit μ b' hk (hp n hn) (hv n hn) (hs n hn T hpos)
    exact hx

/-- Direct use of the downstream estimate interface. The argument needs
neither uniform square moments nor a new per-field second moment input. -/
theorem marked_clock_strong (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (driver : DriverForm Pn Fn μ γ u a b) :
    StripClock Pn t b γ u ∧ SeparateClock Pn t b γ u := by
  suffices hc : StripClock Pn t b γ u from ⟨hc,separate_clock b u hc⟩
  have second := marked_second_driver μ b h u ht hp hv driver
  have mean := driver_heat_mean μ b h u ht hp hv driver
  rcases ht.eq_or_lt with ht|ht
  · subst t
    exact empty_clock b u (zero_lt_one.trans h.lower)
  let : ∀ n, IsProbabilityMeasure (levelLaw Pn n) := fun n => level_prob n
  have hm : HeatMean (levelLaw Pn) μ t (values (packed u)) := by
    simpa only [HeatMean,level_integral,packed_value,FieldMean] using mean
  have hs : SecondEstimate (levelLaw Pn) (box t) a γ (values (packed u))
      (Conditional.marks b γ (packed u)) := by
    simpa only [SecondEstimate,uniform,level_integral,normP,mass,packed_value,packed_mark] using second
  have hc := SHEClosed.Conditional.marked_clock_from_estimate (levelLaw Pn) μ ht h.lower h.upper
    h.power h.sub (values (packed u)) (Conditional.marks b γ (packed u)) (fun n hn => ENNReal.continuous_coe.measurable.comp
      (packed_meas u n (hp n hn))) hm hs
  simpa only [ClockBounds,StripClock,uniform,level_integral,normP,mass,packed_value,packed_mark] using hc

theorem marked_clock_original (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (driver : OriginalDriver Pn Fn μ γ u a b) :
    StripClock Pn t b γ u ∧ SeparateClock Pn t b γ u := by
  obtain ⟨hv,dr⟩ := original_inputs μ b h u hp driver
  exact marked_clock_strong μ b h u ht hp hv dr

end SHEUnified.K2

#check SHEUnified.K2.driver_heat_mean
#print axioms SHEUnified.K2.driver_heat_mean
#check SHEUnified.K2.marked_clock_strong
#print axioms SHEUnified.K2.marked_clock_strong
#check SHEUnified.K2.marked_clock_original
#print axioms SHEUnified.K2.marked_clock_original
