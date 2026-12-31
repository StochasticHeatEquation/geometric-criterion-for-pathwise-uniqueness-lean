import Unified.ResolveWalshLimit
import Unified.WalshClock

/-! Identification of the deterministic-time and stopped clocks in the
native local Walsh representation. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian.WalshExp
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ → ℝ}

omit m in
lemma stop_clock (H : ℝ≥0 → Ω → ℝ → ℝ) (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    pathEnergy (stopField τ H) T ω = stoppedProcess (pathEnergy H) τ T ω := by
  let u := min (T:WithTop ℝ≥0) (τ ω)
  have hu : u ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top T)).ne
  change _ = pathEnergy H u.untopA ω
  rw [pathEnergy,pathEnergy,← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  have he : s ≤ (u.untopA:ℝ) ↔ s ≤ (T:ℝ) ∧ (s.toNNReal:WithTop ℝ≥0) ≤ τ ω := by
    rw [← Real.toNNReal_le_iff_le_coe,← WithTop.coe_le_coe,WithTop.untopA_eq_untop hu,
      WithTop.coe_untop]
    unfold u
    rw [le_min_iff,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe]
  by_cases hs : s ∈ Ioc (0:ℝ) (T:ℝ)
  · by_cases hτ : (s.toNNReal:WithTop ℝ≥0) ≤ τ ω
    · rw [indicator_of_mem hs,indicator_of_mem (show s ∈ Ioc (0:ℝ) (u.untopA:ℝ) from
        ⟨hs.1,he.mpr ⟨hs.2,hτ⟩⟩)]
      simp only [spatialEnergy,stopField,Real.toNNReal_pos.mpr hs.1,hτ,and_self,ite_true]
    · have hn : s ∉ Ioc (0:ℝ) (u.untopA:ℝ) := fun h => hτ (he.mp h.2).2
      rw [indicator_of_mem hs,indicator_of_notMem hn]
      simp only [spatialEnergy,stopField,ite_eq_right (fun h => hτ h.2 : ¬(0<s.toNNReal ∧ (s.toNNReal:WithTop ℝ≥0) ≤ τ ω))]
      simp
  simp [indicator,mem_Ioc,he,show ¬(0 < s ∧ s ≤ (T:ℝ)) from hs]
  grind

omit [IsProbabilityMeasure P] in
lemma window_sq (h : PredictableField F H) (T : ℝ≥0) (ω : Ω)
    (hf : pathEnergy H T ω ≠ ∞) :
    pathSq (zeroExtendField (timeWindow 0 T H)) ω = (pathEnergy H T ω).toReal := by
  let f := fun p : ℝ × ℝ => zeroExtendField (timeWindow 0 T H) (p.1,ω,p.2)^2
  have hm : Measurable f := ((h.timeWindow 0 T).measurable_zeroExtend.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).pow_const _
  let E := fun s => ∫⁻ x, ENNReal.ofReal (f (s,x))
  have he : (∫⁻ s, E s) = pathEnergy H T ω := by
    rw [pathEnergy,← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ioc (0:ℝ) (T:ℝ)
    · have ht : s.toNNReal ∈ Ioc 0 T :=
        ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      simp only [indicator_of_mem hs,E,f,zeroExtendField,ite_eq_left hs.1.le,timeWindow,
        ite_eq_left ht,spatialEnergy,Real.eNorm_of_nonneg (sq_nonneg _)]
    have ht : s.toNNReal ∉ Ioc 0 T := fun h' =>
      hs ⟨Real.toNNReal_pos.mp h'.1,Real.toNNReal_le_iff_le_coe.mp h'.2⟩
    simp only [E,f,zeroExtendField,timeWindow,ite_eq_right ht,indicator_of_notMem hs]
    simp
  have hmE : Measurable E := hm.ennreal_ofReal.lintegral_prod_right'
  have hfin : ∀ᵐ s ∂volume, E s < ∞ := ae_lt_top hmE (he.trans_ne hf)
  rw [← he,← integral_toReal hmE.aemeasurable hfin]
  apply integral_congr_ae
  filter_upwards with t
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    (hm.comp measurable_prodMk_left).aestronglyMeasurable

variable [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H)

def logValue (t : ℝ≥0) (ω : Ω) := -(Real.sqrt 2) * localIntegral W h hl t ω -
  (pathEnergy H t ω).toReal

lemma logValue_meas (t : ℝ≥0) : Measurable[F t] (logValue W h hl t) :=
  (measurable_const.mul ((localIntegral_spec W h hl).2.2.1 t).measurable).sub
    (h.measurable_pathEnergy t).ennreal_toReal

theorem cap_exp (n : ℕ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (T : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    (∫⁻ ω in A, posExp (stoppedProcess (stoppedProcess (logValue W h hl)
      (energyStop H n)) τ T ω) ∂P) = P A := by
  let U := energyStop H n
  let G := stopField τ (stopField U H)
  have hn := h.isStoppingTime_energyStop n
  have hp : PredictableField F G := (h.stopField hn).stopField hτ
  have hf : MemLp (zeroExtendField G) 2 (full P) := stopField_memLp hτ (h.memLp_energyStop n)
  have hc (ω) : pathEnergy G T ω ≤ n := by
    refine le_trans ?_ (stopped_pathEnergy_le H n ω)
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    apply lintegral_mono
    intro x
    simp only [G,U,zeroExtendField,ite_eq_left hs.1.le,stopField]
    split_ifs <;> simp
  have he (ω) := window_sq hp T ω (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (hc ω))
  have hb (ω) : pathSq (zeroExtendField (timeWindow 0 T G)) ω < (n:ℝ)+1 := by
    rw [he]
    have hm := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (hc ω)
    rw [ENNReal.toReal_natCast] at hm
    exact hm.trans_lt (lt_add_one _)
  have hx := bounded_exp W (hp.timeWindow 0 T) (timeWindow_memLp hf 0 T)
    (by positivity : 0 ≤ (n:ℝ) + 1) (ae_of_all _ hb) (-Real.sqrt 2) hA
  have hs := (localIntegral_spec W h hl).1
  have hv := integralUpTo_stopped_ae W (h.stopField hn) (h.memLp_energyStop n)
    hτ (hs.2 n) (continuous_stopped_path _ hs.1) T
  refine Eq.trans (lintegral_congr_ae ?_) hx
  filter_upwards [ae_restrict_of_ae hv] with ω hw
  change _ = posExp (-Real.sqrt 2 * integralUpTo W hp hf T ω - _)
  rw [hw,he,neg_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hu : pathEnergy (stopField U H) = stoppedProcess (pathEnergy H) U :=
    funext fun t => funext fun ω => stop_clock _ _ t ω
  unfold G
  rw [stop_clock,hu]
  rfl

end Unified.Gaussian.WalshExp
#print axioms Unified.Gaussian.WalshExp.cap_exp
