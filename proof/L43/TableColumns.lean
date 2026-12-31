import L43.ClosedBatch
import L44.RawRows

/-! The pre-insertion forcing is represented by an ordinary finite sum
of rows. This applies to any table, including times equal to zero, to
the horizon, and to infinity. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable {n : ℕ} {I : Inserts F n} {ξ : Ω → FiniteMeasure ℝ}
    {K : RowK} {d : ℝ} {B : TestFamily} {V : Theory10.Window}
open Unified.Theory10.Window (slab lag)
variable {A : Heat}

theorem one_column (K : RowK) (r : WithTop ℝ≥0) (η : FiniteMeasure ℝ)
    {z : ST} (ht : z.1 ≤ T) :
    (if r < (z.1 : WithTop ℝ≥0) then impulse K r η (realPoint z) else 0) =
    (if r < (T : WithTop ℝ≥0) then born K 0 r.untopA η z else 0) := by
  by_cases hr : r = ⊤
  · subst r
    rw [ite_eq_right (not_lt.mpr le_top),ite_eq_right (not_lt.mpr le_top)]
  obtain ⟨s,rfl⟩ := WithTop.ne_top_iff_exists.mp hr
  have ut : (s : WithTop ℝ≥0).untopA = s := WithTop.untopA_eq_untop hr
  unfold impulse
  simp only [WithTop.coe_lt_coe,ut]
  by_cases hs : s < z.1
  · simp [hs,hs.trans_le ht,realPoint,born,act,spread,
      Unified.DotTakeover.L44.spread,elapsed,lag]
  rw [ite_eq_right hs]
  by_cases h : s < T
  · simp [hs,h,born,act,Unified.DotTakeover.L44.spread,elapsed]
  rw [ite_eq_right h]

theorem input_as_table (K : RowK) (I : Inserts F n) (ξ : Ω → FiniteMeasure ℝ)
    (T : ℝ≥0) (ω : Ω) : ∀ᵐ p ∂box T univ,
      data I K ξ ω (realPoint p) = tableInput K 0 T ξ I ω p := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  have ep : 0 < p.1 := hp.1.1
  rw [data,beforeInput,tableInput]
  congr 1
  · simp [initial,realPoint,birth,act,spread,Unified.DotTakeover.L44.spread,elapsed,ep,lag]
  apply Finset.sum_congr rfl
  intro i _
  have e : (realPoint p).1.toNNReal = p.1 := by simp [realPoint]
  rw [e]
  exact one_column K _ _ hp.1.2

def RawTable (K : RowK) (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, vecTest u ω z =
    (tableInput K 0 T ξ I ω z + impulses (D.N ω) K 0 T U δ M c u ω z) -
      act (box T univ) (Unified.DotTakeover.L44.spread K 0) (charge a δ c u ω) z

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem table_of_physical (hd : 0 < δ) (hm : δ < M)
    (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] slab K T (s,y))
    (h : Solves D A T U δ M c u (data I K ξ)) :
    RawTable D K T U δ M c u ξ I := by
  have v := physical_vector D hu hb hc A T M δ hd hm u _ h
  filter_upwards [v,drift_rep hu hb hc a δ h.1 h.2.1 hk ha,
    impulse_rep D hu hb hc hd M h.1 h.2.1 hk ha] with ω he hd' hj
  filter_upwards [strip_ae he,input_as_table K I ξ T ω,hd',hj,volume_ae T
    (Lp.coeFn_sub (rawImpulse D A T U δ M c u ω)
      (vectorDrift a T U δ (drive A T c u) ω))] with p hz hf hp hq he'
  rw [he',Pi.sub_apply,hf,hp,hq,← add_sub_assoc] at hz
  have time : (p.1 : ℝ).toNNReal = p.1 := by simp
  simpa only [slice,realPoint,time,vecTest] using hz

end Unified.Theory11.BandClosure
