import Unified.Local17.BackwardStop
import Unified.DotTakeover.Group13Clock

/- The first *weak* crossing in [r,1) is allowed to occur strictly
   before the strict crossing used for internal stochastic localization.
   The two times need not agree on a level plateau. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace ClockHit
open Unified.Tail Unified.Local17.Backward

variable {Ω : Type*} {H : ℝ≥0 → Ω → ℝ → ℝ} {a γ : ℝ} {r : ℝ≥0}

def hit (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) : WithTop ℝ≥0 :=
  sInf {u | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = u ∧ r ≤ s ∧ s < 1 ∧
    (n : ℝ≥0∞) ≤ clock a r s H w}

def tau (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) : ℝ≥0 :=
  (min (hit a r H n w) (↑(max r (cutoff n)) : WithTop ℝ≥0)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right ..))

def amount (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :=
  clock a r (tau a r H n w) H w

theorem tau_coe (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    (↑(tau a r H n w) : WithTop ℝ≥0) = min (hit a r H n w) ↑(max r (cutoff n)) :=
  WithTop.coe_untop _ _

theorem tau_formula (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (w : Ω) :
    (↑(tau a r H n w) : WithTop ℝ≥0) = min (hit a r H n w)
      ↑(max r (1-1/(n:ℝ)).toNNReal) := by
  rw [tau_coe,cutoff,if_neg (Nat.ne_of_gt hn)]

theorem tau_mem (a : ℝ) (hr : r < 1) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    tau a r H n w ∈ Ico r 1 := by
  constructor
  · rw [← WithTop.coe_le_coe,tau_coe]
    refine le_min ?_ (WithTop.coe_le_coe.mpr (le_max_left ..))
    apply le_sInf
    rintro _ ⟨s,rfl,hs,_,_⟩
    exact WithTop.coe_le_coe.mpr hs
  · have hc : cutoff n < 1 := by
      unfold cutoff
      split
      · exact zero_lt_one
      · rename_i hn
        exact Real.toNNReal_lt_toNNReal_iff (by norm_num : (0:ℝ)<1) |>.mpr
          (sub_lt_self _ (by positivity))
    rw [← WithTop.coe_lt_coe,tau_coe]
    exact lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_coe.mpr (max_lt hr hc))

theorem hit_lt_iff (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ)
    (w : Ω) (t : ℝ≥0) :
    hit a r H n w < ↑t ↔ ∃ s : ℝ≥0, s < t ∧ r ≤ s ∧ s < 1 ∧
      (n : ℝ≥0∞) ≤ clock a r s H w := by
  rw [hit,sInf_lt_iff]
  exact ⟨fun ⟨_,⟨s,rfl,h⟩,hs⟩ => ⟨s,WithTop.coe_lt_coe.mp hs,h⟩,
    fun ⟨s,hs,h⟩ => ⟨s,⟨s,rfl,h⟩,WithTop.coe_lt_coe.mpr hs⟩⟩

theorem tau_le_strict_stop (ha : 0 < a) (hr : r < 1) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (n : ℕ) (w : Ω) :
    (↑(tau a r H n w) : WithTop ℝ≥0) ≤ energyStop (control a r H) n w := by
  apply le_sInf
  rintro _ ⟨s,rfl,h⟩
  by_contra! hs
  have ht := (WithTop.coe_lt_coe.mp hs).trans (tau_mem a hr H n w).2
  rw [energy_eq ha,min_eq_left ht.le] at h
  have hsr : r ≤ s := by
    by_contra! hsr
    rw [clock,Ioc_eq_empty_of_le (NNReal.coe_le_coe.mpr hsr.le)] at h
    simp at h
  exact hs.not_ge (by
    rw [tau_coe]
    exact (min_le_left ..).trans (sInf_le (show (↑s : WithTop ℝ≥0) ∈
      {u | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = u ∧ r ≤ t ∧ t < 1 ∧
        (n : ℝ≥0∞) ≤ clock a r t H w} from ⟨s,rfl,hsr,ht,h.le⟩)))

theorem amount_le_level (ha : 0 < a) (hr : r < 1) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (n : ℕ) (w : Ω) : amount a r H n w ≤ n := by
  have h := tau_le_strict_stop ha hr H n w
  rw [amount,← min_eq_left (tau_mem a hr H n w).2.le,← energy_eq ha]
  refine le_trans ?_ (stopped_pathEnergy_le (control a r H) n w)
  rw [pathEnergy,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) (tau a r H n w : ℝ)
  case neg => rw [indicator_of_notMem hs]; exact bot_le
  rw [indicator_of_mem hs]
  have e : (↑s.toNNReal : WithTop ℝ≥0) ≤ energyStop (control a r H) n w :=
    le_trans (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)) h
  simp only [spatialEnergy,zeroExtendField,ite_eq_left hs.1.le,stopField,
    ite_eq_left (And.intro (Real.toNNReal_pos.mpr hs.1) e),le_refl]

variable [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]

theorem hit_stopping (hp : PredictableField F H) (ha : 0 < a) (r : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (hit a r H n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have hd : Dense (range q) := denseRange_denseSeq _
  have he : {w | hit a r H n w < t} =
      ⋃ i : ℕ, ⋃ (_ : r ≤ q i ∧ q i < min t 1),
        {w | (n : ℝ≥0∞) ≤ pathEnergy (control a r H) (q i) w} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,hit_lt_iff]
    constructor
    · rintro ⟨s,hst,hrs,hs,hw⟩
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between (lt_min hst hs)
      refine ⟨i,⟨hrs.trans hi.le,hj⟩,?_⟩
      rw [energy_eq ha,min_eq_left (lt_min_iff.mp hj).2.le]
      exact hw.trans (lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hi.le)))
    · rintro ⟨i,⟨hi,hj⟩,hw⟩
      obtain ⟨ht,hs⟩ := lt_min_iff.mp hj
      rw [energy_eq ha,min_eq_left hs.le] at hw
      exact ⟨q i,ht,hi,hs,hw⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    F.mono (lt_min_iff.mp hi.2).1.le _ (measurableSet_le measurable_const
      ((control_pred hp a r).measurable_pathEnergy (q i)))

theorem tau_stopping (hp : PredictableField F H) (ha : 0 < a) (r : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (fun w => (tau a r H n w : WithTop ℝ≥0)) := by
  simp_rw [tau_coe]
  exact (hit_stopping hp ha r n).min_const _

theorem amount_meas (hp : PredictableField F H) (ha : 0 < a) (hr : r < 1) (n : ℕ) :
    Measurable (amount a r H n) := by
  let Y := stopField (fun w => (tau a r H n w : WithTop ℝ≥0)) H
  have hY : Pred F Y := hp.stopField (tau_stopping hp ha r n)
  have eq : clock a r 1 Y = amount a r H n := by
    funext w
    have hc := NNReal.coe_le_coe.mpr (tau_mem a hr H n w).2.le
    have h₀ := NNReal.coe_nonneg r
    unfold amount clock
    rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    simp only [indicator,mem_Ioc,Y,stopField,Real.toNNReal_pos,WithTop.coe_le_coe,
      Real.toNNReal_le_iff_le_coe]
    split_ifs <;> first | rfl | (solve | simp [ENNReal.zero_rpow_of_pos ha]) | grind
  rw [← eq]
  exact hY.clock a r 1

omit [F.IsRightContinuous] in
theorem cond_mono {P : Measure Ω} [IsProbabilityMeasure P]
    {A U : Ω → ℝ≥0∞} (h : ∀ w, A w ≤ U w) (r : ℝ≥0) :
    P⁻[A | F r] ≤ᵐ[P] P⁻[U | F r] := by
  have he := Group13.fromEvents (P := P) (X := A) (Y := U) (K := 1)
    (F.le r) (fun _ _ => by rw [one_mul]; exact lintegral_mono h)
  simpa only [one_mul] using he

theorem self_bound {x y K : ℝ≥0∞} (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : x ≤ K * (1 + y)) :
    x ≤ (1 + K) * (y + x ^ γ) := by
  rcases le_total x 1 with hx|hx
  · have he : x ≤ x ^ γ := by
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge hx hg'
    rw [add_mul,one_mul]
    exact (he.trans le_add_self).trans le_self_add
  · have he : 1 ≤ x ^ γ := by
      simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hx hg
    rw [add_mul,one_mul,add_comm y]
    exact (h.trans (mul_le_mul_right (add_le_add he le_rfl) _)).trans le_add_self

end ClockHit

#check @ClockHit.tau_formula
#check @ClockHit.tau_stopping
#check @ClockHit.amount_meas
#check @ClockHit.amount_le_level
#print axioms ClockHit.tau_stopping
#print axioms ClockHit.amount_meas
#print axioms ClockHit.amount_le_level
#print axioms ClockHit.self_bound
