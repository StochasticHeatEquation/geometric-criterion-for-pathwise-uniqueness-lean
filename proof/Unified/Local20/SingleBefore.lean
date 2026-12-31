import Unified.Local20.SingleData
import Unified.MildRestart

/-! Restriction before a stopping time for the actual marked integral.
The scalar identity follows the private Foundation proof in LipJump;
here the mark set is arbitrary and the tests read a past spatial slab. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
open Past (test cutoff center obs obs_limit)
variable {τ : Ω → WithTop ℝ≥0} {X Y : Ω → Hilbert}
variable {t T : ℝ≥0}

theorem compensated_before {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (hτ : IsStoppingTime F τ) (hi : Compensated D g I) (hj : Compensated D f J)
    (he : ∀ z : Ω × Point, f z = if (z.2.1 : WithTop ℝ≥0) ≤ τ z.1 then g z else 0)
    (hz : ∀ z : Ω × Point, t < z.2.1 → g z = 0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → I T ω = J T ω := by
  have hfin (ω : Ω) : min (τ ω) (t : WithTop ℝ≥0) ≠ ⊤ :=
    (lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_top _)).ne
  let σ := fun ω => (min (τ ω) (t : WithTop ℝ≥0)).untop (hfin ω)
  have hσ (ω : Ω) : (σ ω : WithTop ℝ≥0) = min (τ ω) (t : WithTop ℝ≥0) :=
    WithTop.coe_untop _ _
  have hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) := by
    simp_rw [hσ]
    exact hτ.min_const t
  have ha : (futureSet t univ).indicator g = 0 := by
    funext z
    by_cases h : z ∈ futureSet t univ
    · exact (indicator_of_mem h g).trans (hz z h.1)
    · exact indicator_of_notMem h g
  have hb : g - (later σ).indicator g = f := by
    funext z
    rw [he, Pi.sub_apply]
    by_cases ht : t < z.2.1
    · rw [hz z ht, ite_self]
      by_cases hh : z ∈ later σ <;> simp [hh,hz z ht]
    have heq : z ∈ later σ ↔ ¬ (z.2.1 : WithTop ℝ≥0) ≤ τ z.1 := by
      change σ z.1 < z.2.1 ↔ _
      rw [← not_le, ← WithTop.coe_le_coe, hσ, le_min_iff, WithTop.coe_le_coe,
        and_iff_left (le_of_not_gt ht)]
    by_cases h : (z.2.1 : WithTop ℝ≥0) ≤ τ z.1
    · rw [ite_eq_left h, indicator_of_notMem (mt heq.mp (not_not.mpr h)),sub_zero]
    · rw [ite_eq_right h, indicator_of_mem (heq.mpr h),sub_self]
  have hc := hi.after t
  have hd := hi.sub (hi.after_stop hs)
  rw [ha] at hc
  rw [hb] at hd
  filter_upwards [hc.unique (Compensated.zero D), hd.unique hj] with ω hw hv
  intro h
  have hst : σ ω = t := WithTop.coe_eq_coe.mp ((hσ ω).trans (min_eq_right h))
  have hz' : I T ω - I (min t T) ω = 0 := hw T
  simpa only [Pi.sub_apply,hst,hz',sub_zero] using hv T

def Prefix (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (X Y : Ω → Hilbert) :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂slab, Cap.Before (τ ω) z → X ω z = Y ω z

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem prefix_of_tests (h : ∀ n v, ∀ᵐ ω ∂P, 0 < τ ω → (cutoff n v : WithTop ℝ≥0) ≤ τ ω →
    ⟪test n v,X ω⟫_ℝ = ⟪test n v,Y ω⟫_ℝ) : Prefix P τ X Y := by
  classical
  have hd := ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr
    (fun i : ℕ => h n (TopologicalSpace.denseSeq Plane i)))
  filter_upwards [hd] with ω hw
  filter_upwards [obs_limit (X ω),obs_limit (Y ω),slab_interior] with z hx hy hz
  intro ht
  refine tendsto_nhds_unique (hx.congr' (Eventually.of_forall fun n => ?_)) hy
  have hc : cutoff n (center n z) < z.1.toNNReal :=
    NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hz.1.le]; exact Past.strictly_past n z hz.1)
  have hp : 0 < τ ω := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ht.1) ht.2
  have he := hw n (Nat.find (Past.found n z)) hp ((WithTop.coe_le_coe.mpr hc.le).trans ht.2)
  rw [Past.test_eq,Past.test_eq] at he
  exact congrArg (fun x : ℝ =>
    (volume.real (Metric.closedBall (center n z) (Past.radius n)))⁻¹ * x) he

theorem image_prefix (hτ : IsStoppingTime F τ)
    (j : Scalar D S (emit η b H) (image η L))
    (k : Scalar D S (emit η b (stopField τ H)) (image η N)) :
    Prefix P τ (image η L 1) (image η N 1) := by
  apply prefix_of_tests
  intro n v
  have h := compensated_before (t := cutoff n v) (T := 1) hτ (j (test n v)) (k (test n v))
  refine (h ?_ ?_).mono fun ω hw _ => hw
  · intro z
    by_cases hz : z.2 ∈ region S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1
    · have hs : 0 < z.2.1 := hz.2.1
      simp only [part,markedSlice,indicator_of_mem hz,emit,rawDriver,linearInput,
        Pi.mul_apply,view,Couple.Lip.slice,stopField,Real.toNNReal_coe]
      by_cases hu : (z.2.1 : WithTop ℝ≥0) ≤ τ z.1
      · rw [ite_eq_left hu,ite_eq_left (And.intro hs hu)]
      · rw [ite_eq_right hu,ite_eq_right (fun h => hu h.2)]
        simp
    · simp only [part,markedSlice,indicator_of_notMem hz,ite_self]
  · intro z hz
    simp [part,markedSlice,indicator,emit,rawDriver,real_inner_smul_right,late η n v hz]

end Unified.Local20.Single
