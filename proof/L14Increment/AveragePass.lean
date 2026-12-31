import L14Increment.FiniteMean
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

open Marked
namespace Passage

variable {φ : ℕ → ℕ} {Z : Ω → Full} {V : ℝ → Ω → ℝ}

def Averaged (R : Rows i hg ν δ) (φ : ℕ → ℕ) (Z : Ω → Full) (P : Measure Ω)
    (f : Resolve.Probe) (r : ℝ) (V : ℝ → Ω → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < r →
    Follows (fun n => R.rich (φ n)) Z (fun n => mean (bounded R (φ n) f r) a b)
      (mean V a b) (law i) P

theorem average_pass (R : Rows i hg ν δ) (hz : Measurable Z) (hφ : StrictMono φ)
    (lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) P)
    {f : Resolve.Probe} (hv : ProcessTest V) (av : Averaged R φ Z P f r V)
    {s : ℝ≥0} {A : Set Ω} (ha : MeasurableSet[history (source i) hz s] A)
    {a b c d : ℝ} (hsa : (s:ℝ) < a) (hab : a < b) (hbr : b < r)
    (hsc : (s:ℝ) < c) (hcd : c < d) (hdr : d < r) :
    (∫ t in Ioc a b, ∫ ω in A, V t ω ∂P) / (b-a) =
      (∫ t in Ioc c d, ∫ ω in A, V t ω ∂P) / (d-c) := by
  rw [← hv.event,← hv.event]
  refine pass_events lim (fun n => R.rich_meas (φ n)) hz (prior_cont (source i) s)
    (fun n => (bounded_test R (φ n) f r).unit (law i) hab) (hv.unit P hab)
    (av a b (s.coe_nonneg.trans_lt hsa) hab hbr)
    (fun n => (bounded_test R (φ n) f r).unit (law i) hcd) (hv.unit P hcd)
    (av c d (s.coe_nonneg.trans_lt hsc) hcd hdr) ?_ A ha
  have lt : Tendsto (fun n => ((φ n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (prog hφ)
  filter_upwards [lt.eventually (eventually_gt_atTop (max b d))] with n hn
  intro S ms
  have mh := R.prior_meas (φ n) s ms
  exact (finite_mean R (φ n) f hsa hab hbr ((le_max_left b d).trans_lt hn) mh).trans
    (finite_mean R (φ n) f hsc hcd hdr ((le_max_right b d).trans_lt hn) mh).symm

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.Averaged
#print axioms SHEUnified.L14Increment.Passage.average_pass
