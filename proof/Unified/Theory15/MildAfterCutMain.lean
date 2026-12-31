import Unified.Theory15.MildAfterCutRead
import Unified.Theory15.MildAfterCutClip

/- V8 mild-after-cut. Every statement concerns the original deterministic
   cut r. A random upper observation time is allowed on a single event. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Local16.ClockRoot

variable {r T v : ℝ≥0}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u b : Paths.Field Ω} {μ : FiniteMeasure ℝ} {a γ : ℝ}

def Prefix (r T : ℝ≥0) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (M : ℝ≥0 → Ω → E r T) (ω : Ω) : Prop :=
  ∀ t ≤ T, (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) =ᵐ[slab r t] fun p =>
    (∫ z, heatKernel (p.1-r) (p.2-z) ∂(X r ω : Measure ℝ)) + (M t ω) p

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- The actual Hilbert integral, on precisely the original open strip,
    with the simultaneous prefix read on the very same trajectory. -/
def Formula (d : Driver P F a) (r T : ℝ≥0) (X : Paths.Process Ω) (u b : Paths.Field Ω) : Prop :=
  ∃ M, Driven d r T b M ∧
    ∀ᵐ ω ∂P, Represents r T X u M ω ∧ Prefix r T X u M ω

open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
variable {d : Driver P F a} {c : Scheme a} {M N : ℝ≥0 → Ω → E r T}

theorem subregion {t : ℝ≥0} (ht : t ≤ T) : region r t ⊆ region r T :=
  prod_mono (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht)) Subset.rfl

theorem read (q : d.Equation c γ μ X u) (j : Driven d r T (amplitude c γ u) M) :
    ∀ᵐ ω ∂P, Represents r T X u M ω ∧ Prefix r T X u M ω := by
  filter_upwards [represents q j,causal q j] with ω hw hc
  refine ⟨hw,fun t ht => ?_⟩
  have hsub := subregion (r:=r) ht
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hw.2.2,
    ae_restrict_of_ae_restrict_of_subset hsub (hc t ht),
    ae_restrict_mem (measurable_region r t)] with p hp he hs
  rw [hp,he hs.1.2]

theorem equation (q : d.Equation c γ μ X u) (r T : ℝ≥0) :
    Formula d r T X u (amplitude c γ u) := by
  obtain ⟨M,j⟩ := exists_driven q r T
  exact ⟨M,j,read q j⟩

/-- An arbitrary upper stop is evaluated on the original path. The
    pointwise-in-time read is already simultaneous, so measurability of
    the time selection is unnecessary for this equality. -/
theorem stopped (q : d.Equation c γ μ X u) (j : Driven d r T (amplitude c γ u) M)
    (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, realField u ω =ᵐ[slab r (min (τ ω) T)] fun p =>
      (∫ z, heatKernel (p.1-r) (p.2-z) ∂(X r ω : Measure ℝ)) +
        (M (min (τ ω) T) ω) p :=
  (read q j).mono fun ω hw => hw.2 _ (min_le_right (τ ω) T)

/-- If the same weak solution is available under two legitimate
    filtrations, every choice of its actual convolution gives the same
    E r T value, and the same reads before every upper stop. No transfer
    of a noise to an arbitrary enlarged filtration is postulated. -/
theorem change_filtration {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous]
    {e : Driver P G a} (q : d.Equation c γ μ X u) (q' : e.Equation c γ μ X u)
    (j : Driven d r T (amplitude c γ u) M) (k : Driven e r T (amplitude c γ u) N) :
    ∀ᵐ ω ∂P, M T ω = N T ω ∧ ∀ t ≤ T, M t ω =ᵐ[slab r t] N t ω := by
  filter_upwards [read q j,read q' k] with ω hw hv
  refine ⟨same_value hw.1 hv.1,fun t ht => ?_⟩
  filter_upwards [hw.2 t ht,hv.2 t ht] with p hp hs
  exact add_left_cancel (hp.symm.trans hs)

theorem short (q : d.Equation c γ μ X u) (r h : ℝ≥0) :
    Formula d r (r+h) X u (amplitude c γ u) :=
  equation q _ _

/-- The original unit-horizon assertion with its literal cut quantifier. -/
theorem unit (q : d.Equation c γ μ X u) (r : ℝ≥0) (_hr : r < 1) :
    ∃ M, Driven d r 1 (amplitude c γ u) M ∧ ∀ᵐ ω ∂P,
      (∃ h : MeasureTheory.MemLp (realField u ω) 2 (slab r 1),
        h.toLp (realField u ω) = (∫ z, atom r 1 r z ∂(X r ω : Measure ℝ)) + M 1 ω) ∧
      realField u ω =ᵐ[slab r 1] fun p =>
        (∫ z, heatKernel (p.1-r) (p.2-z) ∂(X r ω : Measure ℝ)) + (M 1 ω) p := by
  obtain ⟨M,j,hm⟩ := equation q r 1
  exact ⟨M,j,hm.mono fun _ hw => hw.1.2⟩

end Unified.Theory15.AfterCut

set_option pp.fullNames true
#check @Unified.Theory15.AfterCut.good_after
#print axioms Unified.Theory15.AfterCut.good_after
#check @Unified.Theory15.AfterCut.split_backward
#print axioms Unified.Theory15.AfterCut.split_backward
#check @Unified.Theory15.AfterCut.terminal
#print axioms Unified.Theory15.AfterCut.terminal
#check @Unified.Theory15.AfterCut.shifted_bound
#print axioms Unified.Theory15.AfterCut.shifted_bound
#check @Unified.Theory15.AfterCut.shifted_cont
#print axioms Unified.Theory15.AfterCut.shifted_cont
#check @Unified.Theory15.AfterCut.pair_cont
#print axioms Unified.Theory15.AfterCut.pair_cont
#check @Unified.Theory15.AfterCut.after_right
#print axioms Unified.Theory15.AfterCut.after_right
#check @Unified.Theory15.AfterCut.after_average
#print axioms Unified.Theory15.AfterCut.after_average
#check @Unified.Theory15.AfterCut.residual_eq
#print axioms Unified.Theory15.AfterCut.residual_eq
#check @Unified.Theory15.AfterCut.residual_right
#print axioms Unified.Theory15.AfterCut.residual_right
#check @Unified.Theory15.AfterCut.residual_ae
#print axioms Unified.Theory15.AfterCut.residual_ae
#check @Unified.Theory15.AfterCut.duality
#print axioms Unified.Theory15.AfterCut.duality
#check @Unified.Theory15.AfterCut.measurable_region
#print axioms Unified.Theory15.AfterCut.measurable_region
#check @Unified.Theory15.AfterCut.slab_eq
#print axioms Unified.Theory15.AfterCut.slab_eq
#check @Unified.Theory15.AfterCut.slab_le
#print axioms Unified.Theory15.AfterCut.slab_le
#check @Unified.Theory15.AfterCut.project_ae
#print axioms Unified.Theory15.AfterCut.project_ae
#check @Unified.Theory15.AfterCut.project_le
#print axioms Unified.Theory15.AfterCut.project_le
#check @Unified.Theory15.AfterCut.project_cont
#print axioms Unified.Theory15.AfterCut.project_cont
#check @Unified.Theory15.AfterCut.project_smul
#print axioms Unified.Theory15.AfterCut.project_smul
#check @Unified.Theory15.AfterCut.bracket_zero
#print axioms Unified.Theory15.AfterCut.bracket_zero
#check @Unified.Theory15.AfterCut.atom_ae
#print axioms Unified.Theory15.AfterCut.atom_ae
#check @Unified.Theory15.AfterCut.observe_pair
#print axioms Unified.Theory15.AfterCut.observe_pair
#check @Unified.Theory15.AfterCut.atom_pair
#print axioms Unified.Theory15.AfterCut.atom_pair
#check @Unified.Theory15.AfterCut.atom_integrable
#print axioms Unified.Theory15.AfterCut.atom_integrable
#check @Unified.Theory15.AfterCut.start_pair
#print axioms Unified.Theory15.AfterCut.start_pair
#check @Unified.Theory15.AfterCut.start_ae
#print axioms Unified.Theory15.AfterCut.start_ae
#check @Unified.Theory15.AfterCut.H_ae
#print axioms Unified.Theory15.AfterCut.H_ae
#check @Unified.Theory15.AfterCut.H_eq
#print axioms Unified.Theory15.AfterCut.H_eq
#check @Unified.Theory15.AfterCut.pred
#print axioms Unified.Theory15.AfterCut.pred
#check @Unified.Theory15.AfterCut.clock
#print axioms Unified.Theory15.AfterCut.clock
#check @Unified.Theory15.AfterCut.scalar
#print axioms Unified.Theory15.AfterCut.scalar
#check @Unified.Theory15.AfterCut.scalar_marked
#print axioms Unified.Theory15.AfterCut.scalar_marked
#check @Unified.Theory15.AfterCut.exists_driven
#print axioms Unified.Theory15.AfterCut.exists_driven
#check @Unified.Theory15.AfterCut.white_pair
#print axioms Unified.Theory15.AfterCut.white_pair
#check @Unified.Theory15.AfterCut.marked_pair
#print axioms Unified.Theory15.AfterCut.marked_pair
#check @Unified.Theory15.AfterCut.driven_pair
#print axioms Unified.Theory15.AfterCut.driven_pair
#check @Unified.Theory15.AfterCut.observe_field
#print axioms Unified.Theory15.AfterCut.observe_field
#check @Unified.Theory15.AfterCut.separate
#print axioms Unified.Theory15.AfterCut.separate
#check @Unified.Theory15.AfterCut.represents
#print axioms Unified.Theory15.AfterCut.represents
#check @Unified.Theory15.AfterCut.same_value
#print axioms Unified.Theory15.AfterCut.same_value
#check @Unified.Theory15.AfterCut.early_meas
#print axioms Unified.Theory15.AfterCut.early_meas
#check @Unified.Theory15.AfterCut.clip_ae
#print axioms Unified.Theory15.AfterCut.clip_ae
#check @Unified.Theory15.AfterCut.clip_inner
#print axioms Unified.Theory15.AfterCut.clip_inner
#check @Unified.Theory15.AfterCut.vanishes
#print axioms Unified.Theory15.AfterCut.vanishes
#check @Unified.Theory15.AfterCut.exhaust
#print axioms Unified.Theory15.AfterCut.exhaust
#check @Unified.Theory15.AfterCut.white_const
#print axioms Unified.Theory15.AfterCut.white_const
#check @Unified.Theory15.AfterCut.marked_const
#print axioms Unified.Theory15.AfterCut.marked_const
#check @Unified.Theory15.AfterCut.clipped
#print axioms Unified.Theory15.AfterCut.clipped
#check @Unified.Theory15.AfterCut.causal
#print axioms Unified.Theory15.AfterCut.causal
#check @Unified.Theory15.AfterCut.subregion
#print axioms Unified.Theory15.AfterCut.subregion
#check @Unified.Theory15.AfterCut.read
#print axioms Unified.Theory15.AfterCut.read
#check @Unified.Theory15.AfterCut.equation
#print axioms Unified.Theory15.AfterCut.equation
#check @Unified.Theory15.AfterCut.stopped
#print axioms Unified.Theory15.AfterCut.stopped
#check @Unified.Theory15.AfterCut.change_filtration
#print axioms Unified.Theory15.AfterCut.change_filtration
#check @Unified.Theory15.AfterCut.short
#print axioms Unified.Theory15.AfterCut.short
#check @Unified.Theory15.AfterCut.unit
#print axioms Unified.Theory15.AfterCut.unit
#check @Unified.Mild.Operator.time_average
#print axioms Unified.Mild.Operator.time_average
#check @Unified.Mild.Operator.terminal
#print axioms Unified.Mild.Operator.terminal
#check @Unified.Mild.Operator.smoothed_average
#print axioms Unified.Mild.Operator.smoothed_average
#check @Unified.Conv.separate
#print axioms Unified.Conv.separate
#check @Unified.Conv.atom_pair_integral
#print axioms Unified.Conv.atom_pair_integral
#check @Unified.Conv.RootPath.gaussian_clock
#print axioms Unified.Conv.RootPath.gaussian_clock
#check @Unified.Conv.RootPath.stable_clock
#print axioms Unified.Conv.RootPath.stable_clock
#check @Unified.Tail.walsh_exists
#print axioms Unified.Tail.walsh_exists
#check @Unified.Tail.jump_exists
#print axioms Unified.Tail.jump_exists
#check @Unified.Tail.Walsh.scalarize
#print axioms Unified.Tail.Walsh.scalarize
#check @Unified.Tail.Jump.scalarize
#print axioms Unified.Tail.Jump.scalarize
#check @Unified.Gaussian.local_after
#print axioms Unified.Gaussian.local_after
#check @Unified.Stable.Compensated.after
#print axioms Unified.Stable.Compensated.after
#check @Unified.Theory15.equation_mild
#print axioms Unified.Theory15.equation_mild

#print Unified.Theory15.AfterCut.after
#print Unified.Theory15.AfterCut.slab
#print Unified.Theory15.AfterCut.region
#print Unified.Theory15.AfterCut.E
#print Unified.Theory15.AfterCut.atom
#print Unified.Theory15.AfterCut.bracket
#print Unified.Theory15.AfterCut.H
#print Unified.Theory15.AfterCut.Driven
#print Unified.Theory15.AfterCut.Represents
#print Unified.Theory15.AfterCut.Prefix
#print Unified.Theory15.AfterCut.Formula
#print Unified.Theory15.AfterCut.start
#print Unified.Local16.ClockRoot.realField
#print Unified.Local16.ClockRoot.Driver.Equation
#print Unified.Tail.Walsh
#print Unified.Tail.Jump
