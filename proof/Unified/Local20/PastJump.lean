import Unified.Local20.PastBall
import Unified.Local20.RawClock
import Unified.ConvStable
import Unified.MildStableRisk

/-! The terminal marked convolution tested on a deterministic ball
is known at the upper time of that ball. -/
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20.Past
open Unified.Stable

theorem ball_finite (n : ℕ) (q : Plane) : slab (closedBall q (radius n)) ≠ ∞ :=
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne (slab_le _)

def test (n : ℕ) (q : Plane) : Hilbert :=
  indicatorConstLp 2 measurableSet_closedBall (ball_finite n q) (1:ℝ)

theorem test_eq (n : ℕ) (q : Plane) (Y : Hilbert) :
    ⟪test n q,Y⟫_ℝ = ∫ z in closedBall q (radius n), Y z ∂slab :=
  L2.inner_indicatorConstLp_one measurableSet_closedBall (ball_finite n q) Y

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {H : Ω → Field} {M : ℝ≥0 → Ω → Hilbert} {S : Ω → Hilbert}

omit m in
theorem test_after (n : ℕ) (q : Plane) {s : ℝ≥0} (h : cutoff n q < s)
    (H : Ω → Field) (ω : Ω) (z : ℝ) : ⟪test n q,driver H s ω z⟫_ℝ = 0 := by
  change ⟪test n q, H ω (s,z) • atom (s,z)⟫_ℝ = 0
  rw [real_inner_smul_right,test_eq]
  suffices (∫ p in closedBall q (radius n), atom (s,z) p ∂slab) = 0 by rw [this,mul_zero]
  by_cases ht : (s:ℝ) ∈ Icc (0:ℝ) 1
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (atom_ae (p := (s,z)) ht)] with p hp he
    have hd : |p.1 - q.1| ≤ radius n := by
      rw [mem_closedBall,Prod.dist_eq,Real.dist_eq] at hp
      exact (max_le_iff.mp hp).1
    have hq : q.1 + radius n ≤ (s:ℝ) :=
      Real.toNNReal_le_iff_le_coe.mp h.le
    rw [he,kernel_zero (by linarith [(abs_le.mp hd).2]),Pi.zero_apply]
  · have hz : atom (s,z) = 0 := dite_eq_right ht
    rw [hz]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 slab))

variable {ι : Type*} {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F}

theorem jump_known_set {A : Set Stable.Point} (hA : MeasurableSet A) (p : Tail.Pred F (readField H))
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 (driver H) ω ≠ ∞)
    (j : Tail.Jump e D (driver H) 0 1 A M) (n : ℕ) (q : Plane) :
    Measurable[F (cutoff n q)] (fun ω => ⟪test n q,M 1 ω⟫_ℝ) := by
  let s := cutoff n q
  let g := markedSlice (fun ω t z => ⟪test n q,driver H t ω z⟫_ℝ) 0 1 A
  have hi := j.scalarize (driver_pred p) hA hf (test n q)
  have hzero : (futureSet s univ).indicator g = 0 := by
    funext w
    by_cases hw : w ∈ futureSet s (univ : Set Ω)
    · rw [indicator_of_mem hw]
      simp [g, markedSlice, indicator, test_after n q hw.1 H]
    · exact indicator_of_notMem hw _
  have h1 := hi.after s
  have h2 := hi.sub hi
  rw [sub_self] at h2
  rw [show (futureSet s univ).indicator
    (markedSlice (fun ω t z => ⟪test n q,driver H t ω z⟫_ℝ) 0 1 A) = 0 from hzero] at h1
  have he : (fun ω => ⟪test n q,M 1 ω⟫_ℝ) =ᵐ[P]
      (fun ω => ⟪test n q,M (min s 1) ω⟫_ℝ) := by
    filter_upwards [h1.unique h2] with ω hh
    exact sub_eq_zero.mp (by simpa using hh 1)
  have hm : Measurable[F s] (fun ω => ⟪test n q,M (min s 1) ω⟫_ℝ) :=
    (show Continuous (fun x : Hilbert => ⟪test n q,x⟫_ℝ) by fun_prop).measurable.comp
      ((j.1 (min s 1)).mono (F.mono (min_le_left ..)) le_rfl)
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hA)
  filter_upwards [he] with ω hω
  simp only [mem_preimage,hω]

theorem jump_known (p : Tail.Pred F (readField H))
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 (driver H) ω ≠ ∞)
    (j : Tail.Jump e D (driver H) 0 1 univ M) (n : ℕ) (q : Plane) :
    Measurable[F (cutoff n q)] (fun ω => ⟪test n q,M 1 ω⟫_ℝ) :=
  jump_known_set MeasurableSet.univ p hf j n q

theorem jump_obs_set {A : Set Stable.Point} (hA : MeasurableSet A) (hs : Measurable[F 0] S) (p : Tail.Pred F (readField H))
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 (driver H) ω ≠ ∞)
    (j : Tail.Jump e D (driver H) 0 1 A M) (n : ℕ) (q : Plane) :
    Measurable[F (cutoff n q)] (fun ω => obs n q ((S + M 1) ω)) := by
  simp only [obs, ← test_eq, Pi.add_apply, inner_add_right]
  have hm : Measurable[F 0] (fun ω => ⟪test n q,S ω⟫_ℝ) :=
    (show Continuous (fun x : Hilbert => ⟪test n q,x⟫_ℝ) by fun_prop).measurable.comp hs
  exact measurable_const.mul ((hm.mono (F.mono bot_le) le_rfl).add (jump_known_set hA p hf j n q))

theorem jump_obs (hs : Measurable[F 0] S) (p : Tail.Pred F (readField H))
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 (driver H) ω ≠ ∞)
    (j : Tail.Jump e D (driver H) 0 1 univ M) (n : ℕ) (q : Plane) :
    Measurable[F (cutoff n q)] (fun ω => obs n q ((S + M 1) ω)) :=
  jump_obs_set MeasurableSet.univ hs p hf j n q

end Unified.Local20.Past

#check Unified.Local20.Past.jump_obs
#print axioms Unified.Local20.Past.test_after
#print axioms Unified.Local20.Past.jump_known
#print axioms Unified.Local20.Past.jump_obs
#print axioms Unified.Local20.Past.jump_known_set
#print axioms Unified.Local20.Past.jump_obs_set
