import DotRecordedLaw
import DotFinite

/-! Construct the two terminal integrals on the given filtered spaces
from the random field coordinates. The only stochastic input to Source
is the original predictable representative of the indicated L^a field. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DotIntegrals.Recorded
open SHEClosed.Actual.Limit
open SheTheorem Stable SHEClosed.Actual.PathSpace.DotFinite
variable {E Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {a : ℝ} {N : ℕ} {X : Ω → E}
    {U : Ω → Plane → ℝ} {u : E → Plane → ℝ} {g : QT N → ℝ}

structure Source (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (N : ℕ) (X : Ω → E)
    (u : E → Plane → ℝ) (U : Ω → Plane → ℝ) : Prop where
  measurable : ∀ ω, Measurable (U ω)
  pred : PredictableField F (sample U)
  represents : ∀ᵐ ω ∂P, u (X ω) =ᵐ[Clock.spaceTime N] U ω

def mult {N : ℕ} (g : QT N → ℝ) (z : Plane) := zeroTest g (z.1.toNNReal,z.2)
def times {S : Type*} (g : QT N → ℝ) (V : S → Plane → ℝ) (x : S) (z : Plane) :=
  mult g z * V x z

theorem mult_meas (hg : Measurable g) (hb : Bornology.IsBounded (range g)) :
    Measurable (mult g) :=
  (zeroTest_good hg hb).1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

theorem times_supported (g : QT N → ℝ) (U : Ω → Plane → ℝ) (ω : Ω) :
    (SHEClosed.Actual.Limit.strip N).indicator (times g U ω) = times g U ω := by
  funext z
  by_cases hz : z ∈ SHEClosed.Actual.Limit.strip N
  · exact indicator_of_mem hz _
  have ht : z.1.toNNReal ∉ Ioo 0 (N:ℝ≥0) := fun h => hz
    ⟨⟨Real.toNNReal_pos.mp h.1,Real.toNNReal_le_iff_le_coe.mp h.2.le⟩,mem_univ _⟩
  rw [indicator_of_notMem hz,times,mult,zeroTest_outside g _ ht,zero_mul]

theorem Source.multiply (h : Source P F N X u U)
    (hg : Measurable g) (hb : Bornology.IsBounded (range g)) :
    Source P F N X (times g u) (times g U) := by
  refine ⟨fun ω => (mult_meas hg hb).mul (h.measurable ω),?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => sample U z.1.1 z.1.2 z.2) := h.pred
    have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) :=
      (Picard.predictable_time (F:=F)).comp (measurable_fst (β:=ℝ))
    simp only [PredictableField,sample,times,mult,Real.toNNReal_coe]
    exact ((zeroTest_good hg hb).1.comp (ht.prodMk measurable_snd)).mul hu
  · filter_upwards [h.represents] with ω hw
    filter_upwards [hw] with z hz using congrArg (mult g z * ·) hz

variable [TopologicalSpace E]

theorem read_times (ha : 1 ≤ a) [Fact (1 ≤ ENNReal.ofReal a)]
    {f : E → Lp ℝ (ENNReal.ofReal a) (Clock.spaceTime N)} (hf : Continuous f)
    (hg : Measurable g) (hb : Bornology.IsBounded (range g)) :
    Read a N (times g (fun x => ⇑(f x))) := by
  obtain ⟨M,hM⟩ := (zeroTest_good hg hb).2
  exact read_lp ha hf (mult_meas hg hb) (M:=M) (fun z => hM _)

theorem Source.all_windows (h : Source P F N X u U) (r : Read a N u)
    (hs : ∀ ω, (SHEClosed.Actual.Limit.strip N).indicator (U ω) = U ω) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, gap a T (U ω) 0 < ∞ := by
  filter_upwards [h.represents] with ω hw
  have h0 := zero_lt_one.trans_le r.lower
  have hu : MemLp (u (X ω)) (ENNReal.ofReal a) (Clock.spaceTime N) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr h0).ne'
      ENNReal.ofReal_ne_top (r.meas _).aestronglyMeasurable, ENNReal.toReal_ofReal h0.le]
    exact lt_top_iff_ne_top.mpr (r.finite _)
  have hv : eLpNorm (U ω) (ENNReal.ofReal a) (Clock.spaceTime N) < ∞ := by
    rw [← eLpNorm_congr_ae hw]
    exact hu.eLpNorm_lt_top
  have hm : MeasurableSet (SHEClosed.Actual.Limit.strip N) := measurableSet_Ioc.prod MeasurableSet.univ
  rw [on_strip,← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,hs ω] at hv
  rw [gap,sub_zero,on_strip]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hv

theorem Source.square (h : Source P F N X u U) (r : Read 2 N u)
    (hs : ∀ ω, (SHEClosed.Actual.Limit.strip N).indicator (U ω) = U ω) :
    LocallySquareIntegrable P (sample U) := by
  intro T
  filter_upwards [h.all_windows r hs T] with ω hw
  have he := path_gap (f:=U) (u:=fun _ _ => 0) ω T (h.measurable ω) measurable_const
  have hz : sample (fun _ : Ω => fun _ : Plane => (0:ℝ)) = 0 := rfl
  rw [hz,sub_zero] at he
  rw [he]
  exact ENNReal.pow_ne_top hw.ne

theorem Source.cost {α : Stable.Index} (h : Source P F N X u U) (r : Read α.val N u)
    (hs : ∀ ω, (SHEClosed.Actual.Limit.strip N).indicator (U ω) = U ω) :
    LocalCost α P (lift positive U) := by
  intro T
  filter_upwards [h.all_windows r hs T] with ω hw
  have h0 := zero_lt_one.trans α.property.1
  have he := lift_spent (ι:=α) (w:=positive) (a:=α.val)
    (f:=U) (u:=fun _ _ => 0) (measurable_id.max measurable_const) (BridgeScale.C_lt_top α).ne
    (fun x => (BridgeScale.cost_scale α x).le) ω (h.measurable ω) measurable_const h0 T
  have hz : lift positive (fun _ : Ω => fun _ : Plane => (0:ℝ)) = 0 := by
    funext z; simp [lift]
  rw [hz,sub_zero] at he
  exact he.trans_lt (ENNReal.mul_lt_top (BridgeScale.C_lt_top α)
    (ENNReal.rpow_lt_top_of_nonneg h0.le hw.ne))

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {D : E → ArrayR} {idx : Record}

/-- The locally stopped Walsh integral with its required normalization. -/
def white (W : WhiteNoise P F) (h : Source P F N X u U) (r : Read 2 N u)
    (hs : ∀ ω, (SHEClosed.Actual.Limit.strip N).indicator (U ω) = U ω) (ω : Ω) :=
  Real.sqrt 2 * localIntegral W h.pred (h.square r hs) N ω

/-- The all-mark compensated integral for the same PRM. -/
def jump (J : MarkedPRM α P F) (h : Source P F N X u U) (r : Read α.val N u)
    (hs : ∀ ω, (SHEClosed.Actual.Limit.strip N).indicator (U ω) = U ω) :=
  J.integral (h.cost r hs) (lift_pred h.pred (measurable_id.max measurable_const)) N

theorem jump_compensated (J : MarkedPRM α P F) (h : Source P F N X u U)
    (r : Read α.val N u) (hs : ∀ ω, (SHEClosed.Actual.Limit.strip N).indicator (U ω) = U ω) :
    ∃ I : ℝ≥0 → Ω → ℝ, Compensated J (lift positive U) I ∧
      Adapted F I ∧ (∀ ω, IsCadlag fun t => I t ω) ∧ I N = jump J h r hs := by
  have hp := lift_pred (w:=positive) h.pred (measurable_id.max measurable_const)
  have hc := h.cost r hs
  exact ⟨_,(J.integral_spec hc hp).compensated hp hc,J.integral_adapted hc hp,
    J.integral_cadlag hc hp,rfl⟩

theorem white_meas (W : WhiteNoise P F) (h : Source P F N X u U) (r : Read 2 N u)
    (hs : ∀ ω, (SHEClosed.Actual.Limit.strip N).indicator (U ω) = U ω) :
    Measurable (white W h r hs) :=
  measurable_const.mul (((localIntegral_spec W h.pred (h.square r hs)).2.2.1 N).measurable.mono
    (F.le _) le_rfl)

theorem jump_meas (J : MarkedPRM α P F) (h : Source P F N X u U)
    (r : Read α.val N u) (hs : ∀ ω, (SHEClosed.Actual.Limit.strip N).indicator (U ω) = U ω) :
    Measurable (jump J h r hs) := by
  obtain ⟨I,_,hi,_,he⟩ := jump_compensated J h r hs
  rw [← he]
  exact (hi N).mono (F.le _) le_rfl

end DotIntegrals.Recorded
end
