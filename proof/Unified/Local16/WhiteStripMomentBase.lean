import Unified.Local17.ShortAgreement
import Unified.Theory05.WhiteDampedMain
import Unified.Theory08.WhiteStripError
import Unified.Local16.TiltStrip
import Unified.Local16.ExpHolder
import Unified.Local16.Sublinear
import Unified.LipEnergy

/-! Use the scalar energy stop of the damped weighted density.
Only pathwise L² under the original law is used for exhaustion. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified.Conv
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16.WhiteStripMoment
open Unified.Local17.Short
open Theory05.Walsh.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {T r : ℝ≥0} {D b γ q M K N : ℝ}
  {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {A : ℝ →ᵇ ℝ}

def density (D b : ℝ) (u : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  Weighted.w D (s,y) * (Real.exp (-b * (s:ℝ)) * (u s ω y : ℝ))

def U (D b : ℝ) (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :=
  ENNReal.ofReal (Weighted.w D p * (Real.exp (-b * p.1) * (u p.1.toNNReal ω p.2 : ℝ)))

/-- A closed threshold, so a plateau at height n stops at its left edge. -/
def reach (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {z | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = z ∧ (n : ℝ≥0∞) ≤ pathEnergy H t ω}

omit m in
theorem reach_lt (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    reach H n ω < t ↔ ∃ s : ℝ≥0, s < t ∧ (n : ℝ≥0∞) ≤ pathEnergy H s ω := by
  rw [reach,sInf_lt_iff]
  exact ⟨fun ⟨_,⟨s,rfl,hs⟩,hst⟩ => ⟨s,WithTop.coe_lt_coe.mp hst,hs⟩,
    fun ⟨s,hst,hs⟩ => ⟨s,⟨s,rfl,hs⟩,WithTop.coe_lt_coe.mpr hst⟩⟩

open TopologicalSpace in
theorem reach_time [F.IsRightContinuous] {H : ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField F H) (n : ℕ) : IsStoppingTime F (reach H n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have hd : Dense (range q) := denseRange_denseSeq _
  have he : {ω | reach H n ω < t} =
      ⋃ i : ℕ, ⋃ (_ : q i < t), {ω | (n : ℝ≥0∞) ≤ pathEnergy H (q i) ω} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,reach_lt]
    constructor
    · rintro ⟨s,hst,hs⟩
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between hst
      exact ⟨i,hj,hs.trans (pathEnergy_mono H ω hi.le)⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨q i,hi,he⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    F.mono hi.le _ (measurableSet_le measurable_const (h.measurable_pathEnergy (q i)))

def stop (D b : ℝ) (u : Paths.Field Ω) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (min (reach (control 2 0 T (density D b u)) n ω) (↑T : WithTop ℝ≥0)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right ..))

omit m in
theorem stop_coe (D b : ℝ) (u : Paths.Field Ω) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    (stop D b u T n ω : WithTop ℝ≥0) =
      min (reach (control 2 0 T (density D b u)) n ω) ↑T := WithTop.coe_untop _ _

omit m in
theorem stop_le_cap (D b : ℝ) (u : Paths.Field Ω) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    stop D b u T n ω ≤ cap 2 0 T (density D b u) n ω := by
  rw [← WithTop.coe_le_coe,stop_coe,cap_coe]
  apply min_le_min _ le_rfl
  apply sInf_le_sInf
  rintro _ ⟨t,rfl,ht⟩
  exact ⟨t,rfl,ht.le⟩

def R (D b : ℝ) (u : Paths.Field Ω) (T : ℝ≥0) (n : ℕ) (ω : Ω) :=
  Weighted.l2 (stop D b u T n ω) (U D b u ω)

theorem pred (D b : ℝ) (hu : Paths.PredictableField F.predictable u) :
    PredictableField F (density D b u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.1.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((Picard.predictable_time (F := F)).comp measurable_fst)
  exact ((Weighted.measurable_w D).comp (ht.prodMk measurable_snd)).mul
    ((measurable_const.mul ht).exp.mul (NNReal.continuous_coe.measurable.comp hu))

theorem meas (D b : ℝ) (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    Measurable (U D b u ω) := by
  have hv : Measurable (fun p : ℝ × ℝ => u p.1.toNNReal ω p.2) :=
    Couple.Lip.slice_meas (show Tail.Pred F u from hu) ω
  exact ((Weighted.measurable_w D).mul ((measurable_const.mul measurable_fst).exp.mul
    (NNReal.continuous_coe.measurable.comp hv))).ennreal_ofReal

theorem l2_eq (D b : ℝ) (hu : Paths.PredictableField F.predictable u) (T : ℝ≥0) (ω : Ω) :
    Weighted.l2 T (U D b u ω) = Tail.clock 2 0 T (density D b u) ω ^ (1/2:ℝ) := by
  rw [Weighted.l2,Weighted.strip,lintegral_prod _ ((meas D b hu ω).pow_const (2:ℝ)).aemeasurable,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,Tail.clock,NNReal.coe_zero]
  apply congrArg (fun x : ℝ≥0∞ => x ^ (1/2:ℝ))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply lintegral_congr
  intro y
  have hn : 0 ≤ density D b u s.toNNReal ω y :=
    mul_nonneg (heatKernel_nonneg _ _) (mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _))
  rw [Real.eNorm_of_nonneg hn]
  simp only [U,density,Real.coe_toNNReal _ hs.1.le]

theorem stop_time [F.IsRightContinuous] (D b : ℝ)
    (hu : Paths.PredictableField F.predictable u) (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (fun ω => (stop D b u T n ω : WithTop ℝ≥0)) := by
  simp_rw [stop_coe]
  exact (reach_time (control_pred (pred D b hu) 2 0 T) n).min_const _

omit m in
theorem stop_le (D b : ℝ) (u : Paths.Field Ω) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    stop D b u T n ω ≤ T :=
  (stop_le_cap D b u T n ω).trans (cap_le ..)

omit m in
theorem stop_lt_iff (D b : ℝ) (u : Paths.Field Ω) {t : ℝ≥0} (ht : t ≤ T) (n : ℕ) (ω : Ω) :
    stop D b u T n ω < t ↔
      ∃ s : ℝ≥0, s < t ∧ (n : ℝ≥0∞) ≤ Tail.clock 2 0 s (density D b u) ω := by
  rw [← WithTop.coe_lt_coe,stop_coe,min_lt_iff,
    or_iff_left (not_lt.mpr (WithTop.coe_le_coe.mpr ht)),reach_lt]
  apply exists_congr
  intro s
  by_cases hs : s < t
  · rw [energy_eq (by norm_num),min_eq_left (hs.le.trans ht)]
  simp [hs]

theorem R_eq (D b : ℝ) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    R D b u T n ω = Tail.clock 2 0 T (stopField
      (fun w => (stop D b u T n w : WithTop ℝ≥0)) (density D b u)) ω ^ (1/2:ℝ) := by
  rw [R,l2_eq D b hu]
  apply congrArg (fun z : ℝ≥0∞ => z ^ (1/2:ℝ))
  have hc := NNReal.coe_le_coe.mpr (stop_le D b u T n ω)
  unfold Tail.clock
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  simp only [indicator,mem_Ioc,stopField,Real.toNNReal_pos,WithTop.coe_le_coe,
    Real.toNNReal_le_iff_le_coe,NNReal.coe_zero]
  split_ifs <;> first | rfl | (solve | simp) | grind

theorem R_meas [F.IsRightContinuous] (D b : ℝ) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (n : ℕ) : Measurable (R D b u T n) := by
  have hp : Tail.Pred F (stopField (fun w => (stop D b u T n w : WithTop ℝ≥0))
      (density D b u)) :=
    (pred D b hu).stopField (stop_time D b hu T n)
  rw [show R D b u T n = _ from funext (R_eq D b hu T n)]
  exact (hp.clock 2 0 T).pow_const _

theorem R_le (D b : ℝ) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    R D b u T n ω ≤ (n:ℝ≥0∞)^(1/2:ℝ) := by
  rw [R,l2_eq D b hu]
  have h := budget_le (by norm_num : (0:ℝ) < 2) 0 T (density D b u) n ω
  rw [budget_eq (by norm_num)] at h
  refine ENNReal.rpow_le_rpow (le_trans ?_ h) (by norm_num)
  exact lintegral_mono_set (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr (stop_le_cap D b u T n ω)))

theorem R_finite [IsProbabilityMeasure Q] (D b : ℝ) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (n : ℕ) (hq : 0 ≤ q) :
    (∫⁻ ω, R D b u T n ω ^ q ∂Q) ≠ ∞ := by
  have hh : (∫⁻ ω, R D b u T n ω ^ q ∂Q) ≤
      ∫⁻ _ : Ω, ((n:ℝ≥0∞)^(1/2:ℝ)) ^ q ∂Q :=
    lintegral_mono fun ω => ENNReal.rpow_le_rpow (R_le D b hu T n ω) hq
  rw [lintegral_const,measure_univ,mul_one] at hh
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hq
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))) hh

theorem decay_le (hb : 0 ≤ b) (s : ℝ≥0) : Real.exp (-b * (s:ℝ)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) s.2)

open Couple.Lip

theorem R_exhaust [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} (sol : Gaussian.Solution W γ μ X u)
    (hQ : Q ≪ P) (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (hb : 0 ≤ b) :
    ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, R D b u T n ω = Weighted.l2 T (U D b u ω) := by
  have hp := pred D b sol.paths.predictable
  filter_upwards [(gaussian_l2 sol).filter_mono hQ.ae_le] with ω hw
  have he : MemLp (slice (density D b u) ω) 2 (Clock.spaceTime T) := by
    apply ((hw T).const_mul (Real.sqrt (2*Real.pi))⁻¹).mono'
      (slice_meas (show Tail.Pred F (density D b u) from hp) ω).aestronglyMeasurable
    rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hmem
    have ht : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := hmem
    have hh : 1 ≤ D/2-p.1 := by linarith [ht.2]
    have hl : 0 < D/2-p.1 := by linarith
    have hw' : heatKernel (D/2-p.1) p.2 ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
      apply (heatKernel_le_at_zero hl p.2).trans
      simp only [heatKernel,ite_eq_left hl,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,
        Real.exp_zero,mul_one]
      exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
        (le_mul_of_one_le_right (by positivity) hh))
    have hn : 0 ≤ slice (density D b u) ω p :=
      mul_nonneg (heatKernel_nonneg _ _) (mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _))
    rw [Real.norm_of_nonneg hn]
    simp only [slice,density,Weighted.w,Real.coe_toNNReal _ ht.1.le]
    have he : Real.exp (-b * p.1) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ht.1.le)
    exact mul_le_mul hw' (mul_le_of_le_one_left (NNReal.coe_nonneg (u p.1.toNNReal ω p.2)) he)
      (mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _)) (by positivity)
  have hz := he.eLpNorm_lt_top
  rw [norm_energy hp] at hz
  have hf : Tail.clock 2 0 T (density D b u) ω ≠ ∞ := by
    have e : Tail.clock 2 0 T (density D b u) ω = pathEnergy (density D b u) T ω := by
      simp only [Tail.clock,NNReal.coe_zero,pathEnergy,spatialEnergy,ENNReal.rpow_two,eNorm_pow]
    intro ha
    rw [← e,ha,ENNReal.top_rpow_of_pos (by norm_num)] at hz
    exact lt_irrefl _ hz
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hf
  filter_upwards [eventually_ge_atTop k] with n hn
  have hh : (T : WithTop ℝ≥0) ≤ reach (control 2 0 T (density D b u)) n ω := by
    by_contra! h
    obtain ⟨t,ht,he'⟩ := (reach_lt _ _ _ T).mp h
    rw [energy_eq (by norm_num),min_eq_left ht.le] at he'
    have hm : Tail.clock 2 0 t (density D b u) ω ≤ Tail.clock 2 0 T (density D b u) ω :=
      lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht.le))
    exact ((he'.trans hm).trans_lt hk).not_ge (Nat.cast_le.mpr hn)
  have ht : stop D b u T n ω = T := WithTop.coe_injective (by rw [stop_coe,min_eq_right hh])
  rw [R,ht]

end Unified.Local16.WhiteStripMoment
