import Unified.Local18.DriftAdapted

/-! Stop at exactly half a dyadic step. The real price has a
continuous primitive on one common full set, independently of the
fixed-time identification with the extended clock. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

def halfCut (n : ℕ) : ℝ≥0 := (stepTime n/2).toNNReal

theorem half_real (n : ℕ) : (halfCut n:ℝ) = stepTime n/2 :=
  Real.coe_toNNReal _ (half_pos (stepTime_pos n)).le

theorem half_le (n : ℕ) (s : ℝ≥0) : (min (halfCut n) s : ℝ≥0).val ≤ stepTime n/2 :=
  (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans_eq (half_real n)

theorem real_shift {Y : ℝ≥0 → ℝ} (hy : IsCadlag Y) (r : ℝ≥0) :
    IsCadlag (fun s => Y (r+s)) := by
  constructor
  · intro t
    refine (hy.isRightContinuous (r+t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (show t < s from hs) r
  · intro t
    refine ⟨Y.leftLim (r+t), (hy.tendsto_nhdsLT_leftLim (r+t)).comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (show s < t from hs) r

omit m in
theorem exp_path {ω : Ω} (hy : IsCadlag (fun t => X t ω))
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) :
    IsCadlag (fun s => windowExp X a b R n l (min (halfCut n) s) ω) := by
  have hc := Tail.cadlag_min (real_shift (flow_cadlag (testWindow a b R n hl)
    (windowPole n) hy) (startAt n)) (halfCut n)
  convert hc using 1
  funext s
  have e := test_window X a b R n hl (half_le n s) ω
  rw [start_index n (half_le n s)] at e
  exact e.symm

theorem drift_path_aux (n : ℕ) {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioc 0 (stepIndex n (halfCut n):ℝ))) :
    Continuous (fun s => ∫ v in Ioc (startAt n:ℝ) (stepIndex n (min (halfCut n) s):ℝ), f v) := by
  let A := Ioc 0 (stepIndex n (halfCut n):ℝ)
  have hg : Integrable (A.indicator f) := (integrable_indicator_iff measurableSet_Ioc).mpr hi
  have c : Continuous (fun s => (stepIndex n (min (halfCut n) s):ℝ)) := by
    unfold stepIndex
    fun_prop
  refine ((hg.continuous_primitive (startAt n:ℝ)).comp c).congr ?_
  intro s
  have hl := index_mono n (show 0 ≤ min (halfCut n) s from bot_le)
  rw [start_zero] at hl
  simp only [Function.comp_apply,intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hl)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  exact indicator_of_mem (show v ∈ A from ⟨(startAt n).coe_nonneg.trans_lt hv.1,
    hv.2.trans (NNReal.coe_le_coe.mpr (index_mono n (min_le_left ..)))⟩) _

variable [F.IsComplete P] [F.IsRightContinuous]

theorem drift_path (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) :
    ∀ᵐ ω ∂P, Continuous (fun s => testDrift X u p.a p.j a b R n hl (min (halfCut n) s) ω) := by
  have hi := (obs_integrable h.paths (true_price h (testWindow a b R n hl)
    (pole_cut n (half_real n).le))).prod_left_ae
  filter_upwards [hi] with ω hw
  exact drift_path_aux n (f := fun v => obsRate X u p.a p.j
    (testWindow a b R n hl) (windowPole n) v ω) hw

end Unified.Local18
