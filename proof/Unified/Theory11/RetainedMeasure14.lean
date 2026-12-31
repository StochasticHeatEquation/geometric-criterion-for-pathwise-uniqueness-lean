import Unified.Theory11.ObservedPRM14
import Unified.DotTakeover.Group13AbsorbingDriver

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail SHEClosed.Actual.Tight Group13.Band
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEG14.V8

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {S : Set Point} {N : Ω → Measure Point}

theorem band_mass (hS : MeasurableSet S) (A : Window a) :
    (intensity a).restrict S (A.carrier ∩ S) = intensity a (A.carrier ∩ S) := by
  rw [Measure.restrict_apply (A.measurable.inter hS)]
  simp [inter_assoc]

theorem band_finite (hS : MeasurableSet S) (A : Window a) :
    (intensity a).restrict S (A.carrier ∩ S) ≠ ∞ := by
  rw [band_mass hS A]
  exact ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left)

/-- Start from the retained measure alone. There is no ambient PRM argument. -/
def Observed.bandDriver (g : Observed ((intensity a).restrict S) P F N)
    (hS : MeasurableSet S) : Restricted a S P F where
  band := hS
  N := N
  eval := g.eval
  count A := countOn N (A.carrier ∩ S)
  measurable A := g.measurable (A.measurable.inter hS)
  version A := g.version (A.measurable.inter hS) (band_finite hS A)
  poisson A := by
    have he := g.count_law (A.measurable.inter hS) (band_finite hS A)
    rw [band_mass hS A] at he
    exact he
  disjoint k A hd := g.count_disjoint k (fun i => (A i).carrier ∩ S)
    (fun i => (A i).measurable.inter hS) (fun i => band_finite hS (A i))
    (fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left)
  past t A ht := g.count_past t (A.measurable.inter hS) (band_finite hS A)
    (fun z hz => ht z hz.1)
  future t := indep_of_indep_of_le_right (g.future t)
    (iSup_le fun A => (Observed.count_future N t (A.val.measurable.inter hS)
      (band_finite hS A.val) (fun z hz => A.property z hz.1)).comap_le)

theorem Observed.band_measure (g : Observed ((intensity a).restrict S) P F N)
    (hS : MeasurableSet S) : (g.bandDriver hS).N = N := rfl

/-- Restricting a full PRM does not change the numerical compensated primitives
of a supported integrand. This statement compares both terms pathwise. -/
theorem primitive_band (D : MarkedPRM a P F) (hS : MeasurableSet S)
    {g : Ω × Point → ℝ} (hg : ∀ x p, p ∉ S → g (x,p) = 0)
    (x : Ω) (n : ℕ) (t : ℝ≥0) :
    primitive a (D.N x) (fun p => g (x,p)) n t =
      (Restricted.ofDriver D hS).approx g n t x := by
  let W := (exhaustion a n).carrier ∩ {p : Point | p.1 ≤ t}
  have hw : MeasurableSet W :=
    (exhaustion a n).measurable.inter (measurableSet_le measurable_fst measurable_const)
  have he (p) (hp : p ∉ S) : clipMark n (g (x,p)) = 0 := by
    rw [hg x p hp,clipMark,min_eq_right (Nat.cast_nonneg _),
      max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _))]
  exact congrArg₂ (fun u v : ℝ => u-v) (integral_on hS hw he (D.N x))
    (integral_on hS hw he (intensity a))

theorem integral_band_iff (D : MarkedPRM a P F) (hS : MeasurableSet S)
    {g : Ω × Point → ℝ} (hg : ∀ x p, p ∉ S → g (x,p) = 0) (I : ℝ≥0 → Ω → ℝ) :
    (Restricted.ofDriver D hS).Integral g I ↔
      Stable.IsIntegral D (fun x p => g (x,p)) I := by
  unfold Restricted.Integral Stable.IsIntegral
  simp_rw [primitive_band D hS hg]

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E}
    {r T : ℝ≥0} {q : ℝ} {D : MarkedPRM a P F} {R : Restricted a S P F}

/-- Any original subwindow, the same random measure and the same process. -/
theorem ambient_band_iff [F.IsComplete P] [F.IsRightContinuous]
    (hS : MeasurableSet S) (h : Pred F H) (hf : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞) :
    (Restricted.ofDriver D hS).IsJump b H r T M ↔ Jump b D H r T S M := by
  have ih (i : ι) := integral_band_iff D hS
    (Restricted.supported S (fun x s y => component b H i s x y) r T)
    (fun t x => inner ℝ (b i) (M t x))
  constructor
  · intro j
    refine ⟨j.1,j.2.1,fun i => ?_⟩
    have hi : ∀ᵐ x ∂P,
        amplitudeClock a (fun x s y => component b H i s x y) r T x < ∞ := by
      filter_upwards [hf] with x hx
      rw [amplitudeClock_eq]
      exact (clock_mono (zero_lt_one.trans a.property.1).le
        (component_le b i) r T x).trans_lt (lt_top_iff_ne_top.mpr hx)
    exact Stable.IsIntegral.compensated
      (g:=markedSlice (fun x s y => component b H i s x y) r T S)
      ((ih i).mp (j.2.2 i)) (markedSlice_pred (H:=fun x s y => component b H i s x y) (component_pred b h i) hS r T)
      (localCost_slice (H:=fun x s y => component b H i s x y) (component_pred b h i) S hi)
  · intro j
    exact ⟨j.1,j.2.1,fun i => (ih i).mpr (j.2.2 i).isIntegral⟩

/-- Test a deterministic increment of the original retained process against an
arbitrary event of its original past. No new integral is chosen at r. -/
theorem retained_event [Countable ι] (j : R.IsJump b H 0 T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val 0 T H x ≠ ∞)
    {G : Set Ω} (hG : MeasurableSet[F r] G) (hq : 1 ≤ q) (hqa : q < a.val) :
    (∫⁻ x in G, maximum r T M x ^ q ∂P) ≤ Group13.Absorbing.poissonConstant a q *
      ∫⁻ x in G, clock a.val r T H x ^ (q/a.val) ∂P := by
  have hx : Measurable (fun x => maximum r T M x ^ q) :=
    (maximum_meas j.1 j.2.1 r T).pow_const q
  have hy : Measurable (fun x => clock a.val r T H x ^ (q/a.val)) :=
    (h.clock a.val r T).pow_const (q/a.val)
  have hG' := orig_past P (cloudLaw a) F (history a) r hG
  have big := (j.lift h hf).local_moment (Restricted.pull_pred P a h) R.band hG' hq hqa
  rw [← orig_lintegral P (cloudLaw a) (F.le r _ hG) hx,
    ← orig_lintegral P (cloudLaw a) (F.le r _ hG) hy]
  exact big

end SHEG14.V8
