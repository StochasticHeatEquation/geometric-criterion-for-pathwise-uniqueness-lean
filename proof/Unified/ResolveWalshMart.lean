import Unified.ResolveWalshClock

/-! Compare two stopping rules to obtain the exponential increment law
on a past event. Weight by an initial random factor via the trimmed
measure, then remove the energy stops by dominated convergence. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian
open WalshExp
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {H : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H)

namespace WalshExp
def cutLog (n : ℕ) := stoppedProcess (logValue W h hl) (energyStop H n)
lemma cutLog_meas (n : ℕ) (t : ℝ≥0) : Measurable (cutLog W h hl n t) := by
  have hs := ((localIntegral_spec W h hl).2.2.2.2 n).stronglyAdapted t
  have he := ((h.stopField (h.isStoppingTime_energyStop n)).measurable_pathEnergy t)
  have he' : Measurable[F t] (stoppedProcess (pathEnergy H) (energyStop H n) t) := by
    rwa [show stoppedProcess (pathEnergy H) (energyStop H n) t =
      pathEnergy (stopField (energyStop H n) H) t from (funext (stop_clock _ _ t)).symm]
  exact ((measurable_const.mul hs.measurable).sub he'.ennreal_toReal).mono (F.le t) le_rfl

lemma cutLog_total (n : ℕ) (t : ℝ≥0) {B : Set Ω} (hB : MeasurableSet[F 0] B) :
    (∫⁻ ω in B, posExp (cutLog W h hl n t ω) ∂P) = P B := by
  refine Eq.trans (lintegral_congr fun ω => ?_)
    (cap_exp W h hl n (isStoppingTime_const F t) t hB)
  rw [stoppedProcess_eq_of_le (τ:=fun _ => (t:WithTop ℝ≥0)) le_rfl]
  rfl

lemma cutLog_set (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫⁻ ω in A, posExp (cutLog W h hl n t ω) ∂P) =
    ∫⁻ ω in A, posExp (cutLog W h hl n s ω) ∂P := by
  classical
  let τ := Aᶜ.piecewise (fun _ => (s:WithTop ℝ≥0)) (fun _ => (t:WithTop ℝ≥0))
  have hτ : IsStoppingTime F τ := isStoppingTime_piecewise_const hst hA.compl
  let Z := cutLog W h hl n
  let g := fun ω => posExp (stoppedProcess Z τ t ω)
  have hg : (∫⁻ ω, g ω ∂P) = 1 := by
    simpa only [Measure.restrict_univ,measure_univ,g,Z,cutLog] using cap_exp W h hl n hτ t (A:=univ) MeasurableSet.univ
  have hs : (∫⁻ ω, posExp (Z s ω) ∂P) = 1 := by
    simpa only [Measure.restrict_univ,measure_univ,Z] using cutLog_total W h hl n s (B:=univ) MeasurableSet.univ
  have hm := F.le _ _ hA
  have ht : (∫⁻ ω in A, g ω ∂P) = ∫⁻ ω in A, posExp (Z t ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hm] with ω hw
    have hh : τ ω = (t:WithTop ℝ≥0) := piecewise_eq_of_notMem _ _ _ (notMem_compl_iff.mpr hw)
    simp only [g,stoppedProcess,hh,min_self]
    rfl
  have hc : (∫⁻ ω in Aᶜ, g ω ∂P) = ∫⁻ ω in Aᶜ, posExp (Z s ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hm.compl] with ω hw
    have hh : τ ω = (s:WithTop ℝ≥0) := piecewise_eq_of_mem _ _ _ hw
    simp only [g,stoppedProcess,hh,min_eq_right (WithTop.coe_le_coe.mpr hst)]
    rfl
  rw [← lintegral_add_compl g hm,ht,hc] at hg
  have hf := (setLIntegral_le_lintegral (μ:=P) Aᶜ (fun ω => posExp (Z s ω))).trans_lt
    (hs.trans_lt ENNReal.one_lt_top)
  rw [← lintegral_add_compl _ hm] at hs
  exact (ENNReal.add_left_inj hf.ne).mp (hg.trans hs.symm)

lemma weighted (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A)
    {D : Ω → ℝ} (hd : Measurable[F 0] D) :
    (∫⁻ ω in A, posExp (-D ω + cutLog W h hl n t ω) ∂P) =
    ∫⁻ ω in A, posExp (-D ω + cutLog W h hl n s ω) ∂P := by
  let Z (r : ℝ≥0) (ω : Ω) := posExp (cutLog W h hl n r ω)
  let U (ω : Ω) := posExp (-D ω)
  have hu : Measurable[F s] U :=
    ((Real.measurable_exp.comp hd.neg).ennreal_ofReal).mono (F.mono zero_le) le_rfl
  have hz (r) : Measurable (Z r) :=
    (Real.measurable_exp.comp (cutLog_meas W h hl n r)).ennreal_ofReal
  let μ (r : ℝ≥0) := ((P.restrict A).withDensity (Z r)).trim (F.le s)
  have he : μ t = μ s := by
    apply @Measure.ext Ω (F s)
    intro B hB
    unfold μ
    have hb := F.le s _ hB
    rw [trim_measurableSet_eq _ hB,trim_measurableSet_eq _ hB,withDensity_apply _ hb,
      withDensity_apply _ hb,Measure.restrict_restrict hb]
    exact cutLog_set W h hl n hst (hB.inter hA)
  have hv (r) : (∫⁻ ω, U ω ∂μ r) =
      (∫⁻ ω in A, posExp (-D ω + cutLog W h hl n r ω) ∂P) := by
    unfold μ
    rw [lintegral_trim _ hu,
      lintegral_withDensity_eq_lintegral_mul _ (hz r) (hu.mono (F.le s) le_rfl)]
    apply lintegral_congr
    intro ω
    rw [posExp_add,mul_comm]
    rfl
  rw [← hv,← hv,he]

end WalshExp

theorem walsh_exp (T : ℝ≥0) {L : ℝ≥0∞} (hL : L < ∞)
    (hb : ∀ᵐ ω ∂P, pathEnergy H T ω ≤ L)
    {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    (∫ ω in A, Real.exp (-(Real.sqrt 2) * localIntegral W h hl T ω -
      (pathEnergy H T ω).toReal) ∂P) = P.real A := by
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hL.ne
  have hm := (Real.measurable_exp.comp ((logValue_meas W h hl T).mono (F.le _) le_rfl))
  change (∫ ω in A, Real.exp (logValue W h hl T ω) ∂P) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hm.aestronglyMeasurable,Measure.real]
  apply congrArg ENNReal.toReal
  refine Eq.trans (lintegral_congr_ae ?_) (cutLog_total W h hl n T hA)
  filter_upwards [ae_restrict_of_ae hb] with ω hw
  have ht : (T:WithTop ℝ≥0) ≤ energyStop H n ω := by
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨r,hr,h⟩
    exact h.not_ge (((pathEnergy_mono H ω hr.le).trans hw).trans hn.le)
  exact congrArg posExp (stoppedProcess_eq_of_le (u:=logValue W h hl) ht).symm

variable {D : Ω → ℝ} {s t T : ℝ≥0}

def walshValue (D : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  Real.exp (-D ω + logValue W h hl t ω)

theorem walsh_adapted (hd : Measurable[F 0] D) : Adapted F (walshValue W h hl D) :=
  fun t => Real.measurable_exp.comp
    (((hd.mono (F.mono zero_le) le_rfl).neg).add (logValue_meas W h hl t))

theorem walsh_mart (hd : Measurable[F 0] D)
    (hb : ∀ᵐ ω ∂P, ∀ r ≤ T, walshValue W h hl D r ω ≤ 1)
    (hst : s ≤ t) (ht : t ≤ T) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, walshValue W h hl D t ω ∂P) =
      ∫ ω in A, walshValue W h hl D s ω ∂P := by
  let Z := fun (n : ℕ) (r : ℝ≥0) (ω : Ω) => posExp (-D ω + cutLog W h hl n r ω)
  have hm (n r) : Measurable (Z n r) := (Real.measurable_exp.comp
    (((hd.mono (F.le _) le_rfl).neg).add (cutLog_meas W h hl n r))).ennreal_ofReal
  have he (r : ℝ≥0) (hr : r ≤ T) :
      Tendsto (fun n => ∫⁻ ω in A, Z n r ω ∂P) atTop
        (𝓝 (∫⁻ ω in A, ENNReal.ofReal (walshValue W h hl D r ω) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => hm n r)
      (fun n => ?_) (by simp [measure_ne_top]) ?_
    · filter_upwards [ae_restrict_of_ae hb] with ω hw
      let u := min (r:WithTop ℝ≥0) (energyStop H n ω)
      have hu : u ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top r)).ne
      have hv : u.untopA ≤ r := by
        rw [← WithTop.coe_le_coe,WithTop.untopA_eq_untop hu,WithTop.coe_untop]
        exact min_le_left ..
      exact (ENNReal.ofReal_le_ofReal (hw _ (hv.trans hr))).trans_eq ENNReal.ofReal_one
    filter_upwards [ae_restrict_of_ae (hl.isLocalizingSequence h).tendsto_top] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw.eventually (lt_mem_nhds (WithTop.coe_lt_top r))] with n hn
    exact congrArg (fun x => posExp (-D ω + x)) (stoppedProcess_eq_of_le (u:=logValue W h hl) hn.le).symm
  have hi (r) : (∫ ω in A, walshValue W h hl D r ω ∂P) =
      (∫⁻ ω in A, ENNReal.ofReal (walshValue W h hl D r ω) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (((walsh_adapted W h hl hd r).mono (F.le _) le_rfl).aestronglyMeasurable)
  rw [hi,hi]
  exact congrArg ENNReal.toReal (tendsto_nhds_unique
    ((he t ht).congr (fun n => weighted W h hl n hst hA hd)) (he s (hst.trans ht)))

end Unified.Gaussian
#print axioms Unified.Gaussian.walsh_exp
#print axioms Unified.Gaussian.walsh_adapted
#print axioms Unified.Gaussian.walsh_mart
