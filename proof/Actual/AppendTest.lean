import Actual.RecoveredTest
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
attribute [local instance] measure_borel measure_countable


abbrev Track := Space × ArrayR
abbrev Ledger := Track × ArrayR

def enter (i : ℕ) (p : Ledger × ℝ) : Ledger :=
  (p.1.1,fun j => if j = i then p.2 else p.1.2 j)

theorem enter_cont (i : ℕ) : Continuous (enter i) := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j => ?_)
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact continuous_snd
  simp only [ite_eq_right h]
  exact (continuous_apply j).comp (continuous_snd.comp continuous_fst)

theorem enter_succ (x : Track) (y : ArrayR) (i : ℕ) :
    enter i (cut i (x,y),y i) = cut (i+1) (x,y) := by
  refine Prod.ext rfl (funext fun j => ?_)
  rcases lt_trichotomy j i with h|rfl|h
  · simp [enter,cut,h,h.ne,h.le]
  · simp [enter,cut]
  · simp [enter,cut,not_lt.mpr h.le,h.ne',h.not_ge]

variable {X : ∀ n, Ωn n → Track} {Z : Ω → Track}
    {M : ∀ n, Ωn n → FiniteMeasure ℝ} {R : Ω → FiniteMeasure ℝ}

/-- It suffices to transport one more coordinate jointly with all the
previous ones. The finite-prefix induction keeps the same subsequence. -/
theorem append_tests (law : TendstoInDistribution X atTop Z Pn P)
    (hm : ∀ n, AEMeasurable (M n) (Pn n)) (hr : AEMeasurable R P)
    (step : ∀ i, TendstoInDistribution
        (fun n ω => cut i (X n ω,readings (M n ω))) atTop
        (fun ω => cut i (Z ω,readings (R ω))) Pn P →
      TendstoInDistribution
        (fun n ω => (cut i (X n ω,readings (M n ω)),readings (M n ω) i)) atTop
        (fun ω => (cut i (Z ω,readings (R ω)),readings (R ω) i)) Pn P) :
    TendstoInDistribution (fun n ω => (X n ω,M n ω)) atTop (fun ω => (Z ω,R ω)) Pn P := by
  apply joint_readings hm hr
  refine law_of_prefix (fun n => (law.forall_aemeasurable n).prodMk
    (readings_meas.comp_aemeasurable (hm n)))
    (law.aemeasurable_limit.prodMk (readings_meas.comp_aemeasurable hr)) ?_
  intro k
  induction k with
  | zero =>
    have hc : Continuous (fun x : Track => (x,(0:ArrayR))) :=
      continuous_id.prodMk continuous_const
    have hz (p : Ledger) : cut 0 p = (p.1,(0:ArrayR)) := by simp [cut,Pi.zero_def]
    simpa only [Function.comp_def,hz] using law.continuous_comp hc
  | succ k ih =>
    simpa only [Function.comp_def,enter_succ] using (step k ih).continuous_comp (enter_cont k)

def exchange (p : Ledger) : Ledger := ((p.1.1,p.2),p.1.2)

theorem exchange_cont : Continuous exchange := by unfold exchange; fun_prop

def insert_value (t : ℝ≥0) (i : ℕ) (z : (Ledger × ℝ) × ℝ) : Ledger × ℝ :=
  (exchange z.1.1,z.2 + slope t (generator i) z.1.1.1.1 + z.1.2)

theorem insert_cont (t : ℝ≥0) (i : ℕ) : Continuous (insert_value t i) :=
  (exchange_cont.comp (continuous_fst.comp continuous_fst)).prodMk
    ((continuous_snd.add ((slope_cont t (generator i)).comp (by fun_prop))).add (by fun_prop))

end SHEClosed.Actual.Slice
