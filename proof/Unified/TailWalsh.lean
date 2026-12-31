import Unified.MildGaussianBase

/-! Stopped Walsh increments. The local construction yields a one-sided
second moment bound by Fatou, with exactly the squared normalization. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)
    (h : PredictableField F H) {U V : Ω → ℝ≥0}

namespace TailWalsh

omit m in
theorem energy_diff (H : ℝ≥0 → Ω → ℝ → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {ω : Ω} (hf : pathEnergy H s ω ≠ ∞) :
    (∫⁻ r in Ioc (s:ℝ) (t:ℝ), spatialEnergy H ω r) = pathEnergy H t ω - pathEnergy H s ω := by
  have hu : Ioc (0 : ℝ) s ∪ Ioc (s : ℝ) t = Ioc 0 (t : ℝ) := by
    ext r
    have hs0 : 0 ≤ (s : ℝ) := s.val_nonneg
    have ht : (s : ℝ) ≤ (t : ℝ) := hst
    simp only [mem_union,mem_Ioc]
    grind
  unfold pathEnergy at *
  rw [← hu,lintegral_union measurableSet_Ioc (show Disjoint (Ioc (0:ℝ) s) (Ioc (s:ℝ) t) from
    disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1)),ENNReal.add_sub_cancel_left hf]

def clipped (U V : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  stopField (fun ω => (V ω : WithTop ℝ≥0)) H - stopField (fun ω => (U ω : WithTop ℝ≥0)) H

variable (hu : IsStoppingTime F (fun ω => (U ω : WithTop ℝ≥0)))
    (hv : IsStoppingTime F (fun ω => (V ω : WithTop ℝ≥0)))

include h hu hv in
theorem clipped_pred : PredictableField F (clipped U V H) := by
  unfold PredictableField
  exact Measurable.sub (h.stopField hv) (h.stopField hu)

omit m in
theorem clipped_eval (huv : U ≤ V) (H : ℝ≥0 → Ω → ℝ → ℝ) (r : ℝ≥0) (ω : Ω) (x : ℝ) :
    clipped U V H r ω x = if r ∈ Ioc (U ω) (V ω) then H r ω x else 0 := by
  have hx := huv ω
  have hs : 0 ≤ U ω := bot_le
  simp only [clipped,stopField,Pi.sub_apply,WithTop.coe_le_coe,mem_Ioc]
  split_ifs <;> simp <;> grind

omit m in
theorem extend_sub (H K : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (H - K) = zeroExtendField H - zeroExtendField K := by
  funext p
  simp only [zeroExtendField,Pi.sub_apply]
  split_ifs <;> simp

variable (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))

omit [IsProbabilityMeasure P] in
include hu hv hf in
theorem clipped_mem :
    MemLp (zeroExtendField (clipped U V H)) 2 (volume.prod (P.prod volume)) := by
  rw [clipped,extend_sub]
  exact (stopField_memLp hv hf).sub (stopField_memLp hu hf)

theorem integral_clipped (t : ℝ≥0) :
    integralUpTo W (clipped_pred h hu hv) (clipped_mem hu hv hf) t =
      integralUpTo W (h.stopField hv) (stopField_memLp hv hf) t -
      integralUpTo W (h.stopField hu) (stopField_memLp hu hf) t := by
  unfold integralUpTo predictableIntegral
  rw [← map_sub]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp (clipped_mem hu hv hf) 0 t).toLp _ =
    (timeWindow_memLp (stopField_memLp hv hf) 0 t).toLp _ -
    (timeWindow_memLp (stopField_memLp hu hf) 0 t).toLp _
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  filter_upwards with p
  simp only [zeroExtendField,timeWindow,clipped,Pi.sub_apply]
  split_ifs <;> simp

omit m in
theorem sliced_bound (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (t : ℝ≥0) (huv : U ≤ V) (ω : Ω)
    (hfin : pathEnergy H (U ω) ω ≠ ∞) :
    (∫⁻ r : ℝ, ∫⁻ x : ℝ, ‖zeroExtendField (timeWindow 0 t (clipped U V
      (stopField (energyStop H n) H))) (r,ω,x) ^ 2‖ₑ) ≤
      pathEnergy H (V ω) ω - pathEnergy H (U ω) ω := by
  rw [← energy_diff H (huv ω) hfin, ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro r
  have hx : r.toNNReal ∈ Ioc (U ω) (V ω) ↔ r ∈ Ioc (U ω : ℝ) (V ω : ℝ) := by
    rw [mem_Ioc,mem_Ioc,Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe]
  by_cases hr : r ∈ Ioc (U ω : ℝ) (V ω : ℝ)
  · rw [indicator_of_mem hr]
    apply lintegral_mono
    intro x
    simp only [zeroExtendField,timeWindow,clipped_eval huv,ite_eq_left (hx.mpr hr),stopField]
    split_ifs <;> simp
  · rw [indicator_of_notMem hr]
    simp only [zeroExtendField,timeWindow,clipped_eval huv,ite_eq_right (mt hx.mp hr)]
    simp

theorem normalized_isometry (t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal ((Real.sqrt 2 * integralUpTo W h hf t ω)^2) ∂P) =
      2 * ∫⁻ ω, ∫⁻ s : ℝ, ∫⁻ x : ℝ,
        ‖zeroExtendField (timeWindow 0 t H) (s,ω,x) ^ 2‖ₑ ∂volume ∂volume ∂P := by
  have he := integralUpTo_sub_secondMoment W h hf (show (0 : ℝ≥0) ≤ t from bot_le)
  rw [integralUpTo_zero, sub_zero] at he
  simp only [mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat]
  rw [lintegral_const_mul' _ _ (by norm_num),
    ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp (integralUpTo W h hf t)).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _),he,
    ofReal_integral_eq_lintegral_ofReal (timeWindow_memLp hf 0 t).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)]
  simp_rw [← Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [(h.timeWindow 0 t).totalEnergy_eq]

variable [F.IsRightContinuous] [F.IsComplete P] (hl : LocallySquareIntegrable P H)

def stage (n : ℕ) (t : ℝ≥0) :=
  integralUpTo W (clipped_pred (h.stopField (h.isStoppingTime_energyStop n)) hu hv)
    (clipped_mem hu hv (h.memLp_energyStop n)) t

omit [F.IsComplete P] in
theorem stage_bound (huv : U ≤ V) (t : ℝ≥0) (n : ℕ) (hl : LocallySquareIntegrable P H)
    (ht : ∀ ω, V ω ≤ t) :
    (∫⁻ ω, ENNReal.ofReal ((Real.sqrt 2 * stage W h hu hv n t ω)^2) ∂P) ≤
      2 * ∫⁻ ω, (pathEnergy H (V ω) ω - pathEnergy H (U ω) ω) ∂P := by
  rw [stage,normalized_isometry]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply lintegral_mono_ae
  filter_upwards [hl t] with ω hω
  exact sliced_bound H n t huv ω (ne_top_of_le_ne_top hω
    (pathEnergy_mono H ω ((huv ω).trans (ht ω))))

theorem stage_eventually (huv : U ≤ V) (t : ℝ≥0) (ht : ∀ ω, V ω ≤ t) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, stage W h hu hv n t ω =
      localIntegral W h hl (V ω) ω - localIntegral W h hl (U ω) ω := by
  let Y := localIntegral W h hl
  have hs := (localIntegral_spec W h hl).1
  have hx (n) : ∀ᵐ ω ∂P, stage W h hu hv n t ω =
      stoppedProcess Y (energyStop H n) (V ω) ω - stoppedProcess Y (energyStop H n) (U ω) ω := by
    have hn := h.isStoppingTime_energyStop n
    have hm := h.memLp_energyStop (P := P) n
    have hb {R : Ω → ℝ≥0} (hr : IsStoppingTime F (fun ω => (R ω : WithTop ℝ≥0)))
        (hh : ∀ ω, R ω ≤ t) :
        ∀ᵐ ω ∂P, integralUpTo W ((h.stopField hn).stopField hr) (stopField_memLp hr hm) t ω =
          stoppedProcess Y (energyStop H n) (R ω) ω := by
      filter_upwards [integralUpTo_stopped_ae W (h.stopField hn) hm hr (hs.2 n)
        (continuous_stopped_path _ hs.1) t] with ω hw
      exact hw.trans (stoppedProcess_eq_of_ge (WithTop.coe_le_coe.mpr (hh ω)))
    rw [stage, integral_clipped W (h.stopField hn) hu hv hm]
    filter_upwards [hb hv ht,hb hu (fun ω => (huv ω).trans (ht ω)),
      Lp.coeFn_sub (integralUpTo W ((h.stopField hn).stopField hv) (stopField_memLp hv hm) t)
        (integralUpTo W ((h.stopField hn).stopField hu) (stopField_memLp hu hm) t)]
      with ω he hf hw
    exact hw.trans (congrArg₂ (· - ·) he hf)
  filter_upwards [ae_all_iff.mpr hx,(hl.isLocalizingSequence h).tendsto_top] with ω he hw
  filter_upwards [hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
  have hh := (WithTop.coe_le_coe.mpr (ht ω)).trans hn.le
  exact (he n).trans (congrArg₂ (· - ·) (stoppedProcess_eq_of_le hh)
    (stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr (huv ω)).trans hh)))

end TailWalsh
open TailWalsh

variable [F.IsRightContinuous] [F.IsComplete P] (hl : LocallySquareIntegrable P H)

theorem stopped_energy_le
    (hu : IsStoppingTime F (fun ω => (U ω : WithTop ℝ≥0)))
    (hv : IsStoppingTime F (fun ω => (V ω : WithTop ℝ≥0)))
    (huv : U ≤ V) (t : ℝ≥0) (ht : ∀ ω, V ω ≤ t) :
    (∫⁻ ω, ENNReal.ofReal ((Real.sqrt 2 * localIntegral W h hl (V ω) ω -
      Real.sqrt 2 * localIntegral W h hl (U ω) ω)^2) ∂P) ≤
      2 * ∫⁻ ω, (pathEnergy H (V ω) ω - pathEnergy H (U ω) ω) ∂P := by
  let Z := fun n ω => ENNReal.ofReal ((Real.sqrt 2 * stage W h hu hv n t ω)^2)
  have hm (n) : Measurable (Z n) :=
    ((measurable_const.mul (Lp.stronglyMeasurable (stage W h hu hv n t)).measurable).pow_const
      (2:ℕ)).ennreal_ofReal
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((lintegral_liminf_le (μ:=P) (u:=atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n =>
      stage_bound W h hu hv huv t n hl ht).frequently))
  filter_upwards [stage_eventually W h hu hv hl huv t ht] with ω hw
  apply Eq.symm
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [hw] with n hn
  simp only [Z,hn,mul_sub]

/-- The same estimate on every event known at the lower stopping time. -/
theorem stopped_energy_le_on
    (hu : IsStoppingTime F (fun ω => (U ω : WithTop ℝ≥0)))
    (hv : IsStoppingTime F (fun ω => (V ω : WithTop ℝ≥0)))
    (huv : U ≤ V) (t : ℝ≥0) (ht : ∀ ω, V ω ≤ t)
    {A : Set Ω} (ha : MeasurableSet[hu.measurableSpace] A) :
    (∫⁻ ω in A, ENNReal.ofReal ((Real.sqrt 2 * localIntegral W h hl (V ω) ω -
      Real.sqrt 2 * localIntegral W h hl (U ω) ω)^2) ∂P) ≤
      2 * ∫⁻ ω in A, (pathEnergy H (V ω) ω - pathEnergy H (U ω) ω) ∂P := by
  classical
  let R := fun ω => if ω ∈ A then V ω else U ω
  have hr : IsStoppingTime F (fun ω => (R ω : WithTop ℝ≥0)) := by
    intro s
    have hb := ((hu.measurableSet _).mp ha).2 s
    have he : {ω | (R ω : WithTop ℝ≥0) ≤ ↑s} =
        ((A ∩ {ω | (U ω : WithTop ℝ≥0) ≤ ↑s}) ∩ {ω | (V ω : WithTop ℝ≥0) ≤ ↑s}) ∪
          (Aᶜ ∩ {ω | (U ω : WithTop ℝ≥0) ≤ ↑s}) := by
      ext ω
      have hh := huv ω
      simp only [R,mem_ofPred_eq,WithTop.coe_le_coe,mem_union,mem_inter_iff,mem_compl_iff]
      split_ifs <;> grind
    rw [he]
    exact (hb.inter (hv s)).union (((hu.measurableSet _).mp ha.compl).2 s)
  have hur : U ≤ R := fun ω => by unfold R; split; exacts [huv ω,le_rfl]
  have hrt : ∀ ω, R ω ≤ t := fun ω => by unfold R; split; exacts [ht ω,(huv ω).trans (ht ω)]
  have hh := stopped_energy_le W h hl hu hr hur t hrt
  rw [← lintegral_indicator (hu.measurableSpace_le _ ha),
    ← lintegral_indicator (hu.measurableSpace_le _ ha)]
  refine le_trans (le_of_eq (lintegral_congr ?_)) (hh.trans (le_of_eq ?_))
  · intro ω
    by_cases hw : ω ∈ A <;> simp [indicator,R,hw]
  · congr 1
    apply lintegral_congr
    intro ω
    by_cases hw : ω ∈ A <;> simp [indicator,R,hw]

/-- Multiplication by a past event after deterministic time s. -/
def pastField (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (A : Set Ω) (q : ℝ≥0) (ω : Ω) (x : ℝ) :=
  (Ioi s ×ˢ A).indicator (fun p => H p.1 p.2 x) (q,ω)

variable {s t : ℝ≥0} {A : Set Ω}

omit [F.IsRightContinuous] in
include h in
theorem pastField_pred (hA : MeasurableSet[F s] A) : PredictableField F (pastField H s A) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm := measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=s) hA
  unfold PredictableField
  convert Measurable.indicator h (measurable_fst (β:=ℝ) hm) using 1
  ext p
  simp only [pastField,indicator]
  split_ifs with ha hb hb
  · rfl
  · exact (hb ha).elim
  · exact (ha hb).elim
  · rfl

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
include hl in
theorem pastField_local (s : ℝ≥0) (A : Set Ω) :
    LocallySquareIntegrable P (pastField H s A) := by
  intro t
  filter_upwards [hl t] with ω hw
  refine ne_top_of_le_ne_top hw (lintegral_mono fun r => lintegral_mono fun x => ?_)
  simp only [pastField,indicator]
  split_ifs <;> simp

theorem localIntegral_event (hst : s ≤ t) (hA : MeasurableSet[F s] A) :
    localIntegral W (pastField_pred h hA) (pastField_local hl s A) t =ᵐ[P]
      A.indicator (fun ω => localIntegral W h hl t ω - localIntegral W h hl s ω) := by
  let K := pastField H s A
  have hk := pastField_pred h hA
  have hK := pastField_local hl s A
  have hf (n) : MemLp (zeroExtendField (stopField (energyStop H n) K))
      2 (volume.prod (P.prod volume)) := by
    apply (h.memLp_energyStop n).mono
      ((hk.stopField (h.isStoppingTime_energyStop n)).measurable_zeroExtend.aestronglyMeasurable)
    filter_upwards with p
    simp only [zeroExtendField,stopField,pastField,indicator]
    split_ifs <;> simp
  have he (n : ℕ) :
      (integralUpTo W (hk.stopField (h.isStoppingTime_energyStop n)) (hf n) t : Ω → ℝ) =ᵐ[P]
        A.indicator (fun ω =>
          integralUpTo W (h.stopField (h.isStoppingTime_energyStop n)) (h.memLp_energyStop n) t ω -
          integralUpTo W (h.stopField (h.isStoppingTime_energyStop n)) (h.memLp_energyStop n) s ω) := by
    have hn := h.isStoppingTime_energyStop n
    obtain ⟨x,hx,hx'⟩ := integralUpTo_event W (h.stopField hn) (h.memLp_energyStop n) hst hA
    have heq : integralUpTo W (hk.stopField hn) (hf n) t = closureIntegral W x := by
      unfold integralUpTo predictableIntegral
      apply congrArg (closureIntegral W)
      apply Subtype.ext
      apply Lp.ext
      refine (timeWindow_memLp (hf n) 0 t).coeFn_toLp.trans (EventuallyEq.trans ?_ hx.symm)
      filter_upwards with p
      have hs : 0 ≤ s := bot_le
      simp only [zeroExtendField,timeWindow,K,stopField,pastField,indicator,
        mem_ofPred_eq,mem_prod,mem_Ioi,mem_Ioc]
      split_ifs <;> first | rfl | grind
    rw [heq]
    exact hx'
  filter_upwards [(hl.isLocalizingSequence h).tendsto_top,ae_all_iff.mpr he,
    ae_all_iff.mpr fun n => localIntegral_agrees_stop W hk hK (h.isStoppingTime_energyStop n) (hf n) t,
    ae_all_iff.mpr fun n => (localIntegral_spec W h hl).1.2 n t,
    ae_all_iff.mpr fun n => (localIntegral_spec W h hl).1.2 n s]
    with ω hw hi ha ht hs
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have hu := ht n
  have hv := hs n
  rw [stoppedProcess_eq_of_le hn.le] at hu
  rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hst).trans hn.le)] at hv
  refine (ha n hn.le).trans ((hi n).trans ?_)
  by_cases hx : ω ∈ A <;> simp [hx,hu,hv]

end Unified.Gaussian
#print axioms Unified.Gaussian.stopped_energy_le
#print axioms Unified.Gaussian.stopped_energy_le_on
#print axioms Unified.Gaussian.localIntegral_event
