import Unified.Local16.CutMassTailRead
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! Conditional size-biased maximal tail, by the exact terminal RN
density and past-event integration. This remains valid without a global
q-moment; use the finite inherited cut bound only on M_r≤B. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Couple SHEUnified.Group11
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {r : ℝ≥0}
    {q B K d : ℝ} {L : ℝ≥0∞}

def massCap (X Y : Paths.Process Ω) (r : ℝ≥0) (B : ℝ) : Set Ω :=
  {w | 1/2 ≤ massDifference X Y w r ∧ massDifference X Y w r ≤ B}

theorem massCap_meas (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t)) :
    MeasurableSet[F r] (massCap X Y r B) :=
  (measurableSet_le measurable_const (ad r)).inter (measurableSet_le (ad r) measurable_const)

theorem tail_density_bound {w : Ω} (hr : r ≤ 2) (hK : 0 < K) (hd : 0 < d) (hq : 1 < q)
    (he : w ∈ massExceeds X Y r 2 K) :
    ENNReal.ofReal (ratio X Y d 2 w) ≤
      ENNReal.ofReal (K^(1-q)/d) * WeakCut.target X Y r q w := by
  obtain ⟨s,hs,hks⟩ := he
  obtain ⟨t,ht,hkt,hm⟩ : ∃ t ∈ Icc r (2:ℝ≥0),
      K < massDifference X Y w t ∧ massDifference X Y w 2 ≤ massDifference X Y w t := by
    by_cases h : massDifference X Y w 2 ≤ massDifference X Y w s
    · exact ⟨s,hs,hks,h⟩
    exact ⟨2,right_mem_Icc.mpr hr,hks.trans (lt_of_not_ge h),le_rfl⟩
  let a := massDifference X Y w t
  have pa : 0 < a := hK.trans hkt
  have hpow : a ≤ K^(1-q)*a^q := by
    have b := Real.rpow_le_rpow_of_nonpos hK hkt.le (show 1-q ≤ 0 by linarith)
    calc
      a = a^(1-q)*a^q := by rw [← Real.rpow_add pa,show 1-q+q=1 by ring,Real.rpow_one]
      _ ≤ K^(1-q)*a^q := mul_le_mul_of_nonneg_right b (Real.rpow_nonneg pa.le _)
  have h := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hm.trans hpow) hd.le)
  have e : K^(1-q)*a^q/d = (K^(1-q)/d)*a^q := by ring
  rw [e,ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hK.le _) hd.le),
      ← ENNReal.ofReal_rpow_of_nonneg pa.le (zero_lt_one.trans hq).le] at h
  have hp : ENNReal.ofReal a ^ q ≤ WeakCut.target X Y r q w := by
    unfold WeakCut.target a
    exact le_iSup₂_of_le t ht le_rfl
  exact h.trans (mul_le_mul_right hp _)

theorem biased_cap_lower (hm : Martingale (ratio X Y d) F P)
    (hn : ∀ᵐ w ∂P, ∀ t, 0 ≤ ratio X Y d t w)
    (hd : 0 < d) (hr : r ≤ 2) {G : Set Ω} (hG : MeasurableSet[F r] G)
    (sub : G ⊆ massCap X Y r B) :
    ENNReal.ofReal (1/(2*d))*P G ≤ Bias.law P (ratio X Y d) 2 G := by
  rw [Bias.event hm hn hr hG,ofReal_integral_eq_lintegral_ofReal (hm.integrable r).integrableOn
    (ae_restrict_of_ae (hn.mono fun w h => h r)),← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (F.le r _ hG)] with w hw
  have h := (sub hw).1
  apply ENNReal.ofReal_le_ofReal
  rw [show 1/(2*d) = (1/2)/d by ring]
  exact div_le_div_of_nonneg_right h hd.le

theorem biased_tail_event (hm : Martingale (ratio X Y d) F P)
    (hn : ∀ᵐ w ∂P, ∀ t, 0 ≤ ratio X Y d t w)
    (hr : r ≤ 2) (hK : 0 < K) (hd : 0 < d) (hq : 1 < q)
    (mom : ∀ᵐ w ∂P, massDifference X Y w r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) w ≤ L)
    {G E : Set Ω} (hG : MeasurableSet[F r] G) (sub : G ⊆ massCap X Y r B)
    (hE : MeasurableSet E)
    (read : ∀ᵐ w ∂P, w ∈ massExceeds X Y r 2 K ↔ w ∈ E) :
    Bias.law P (ratio X Y d) 2 (G ∩ E) ≤
      ENNReal.ofReal (2*K^(1-q))*L*Bias.law P (ratio X Y d) 2 G := by
  let c := ENNReal.ofReal (K^(1-q)/d)
  have e : Bias.law P (ratio X Y d) 2 (G∩E) =
      ∫⁻ w in G∩E, ENNReal.ofReal (ratio X Y d 2 w) ∂P := by
    rw [Bias.law,withDensity_apply _ ((F.le r _ hG).inter hE)]
  have h : (∫⁻ w in G∩E, ENNReal.ofReal (ratio X Y d 2 w) ∂P) ≤
      ∫⁻ w in G∩E, c*WeakCut.target X Y r q w ∂P := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae read,ae_restrict_mem ((F.le r _ hG).inter hE)] with w hw ht
    exact tail_density_bound hr hK hd hq (hw.mpr ht.2)
  have cap : (∫⁻ w in G, WeakCut.target X Y r q w ∂P) ≤ L*P G := by
    rw [← setLIntegral_condLExp (F.le r) P _ hG,← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae mom,ae_restrict_mem (F.le r _ hG)] with w hw hg
    exact hw (sub hg).2
  calc
    Bias.law P (ratio X Y d) 2 (G∩E) ≤ ∫⁻ w in G∩E, c*WeakCut.target X Y r q w ∂P := e ▸ h
    _ = c * (∫⁻ w in G∩E, WeakCut.target X Y r q w ∂P) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ c * (∫⁻ w in G, WeakCut.target X Y r q w ∂P) :=
      mul_le_mul_right (lintegral_mono_set inter_subset_left) _
    _ ≤ c * (L*P G) := mul_le_mul_right cap _
    _ = ENNReal.ofReal (2*K^(1-q))*L*(ENNReal.ofReal (1/(2*d))*P G) := by
      have ec : c = ENNReal.ofReal (2*K^(1-q))*ENNReal.ofReal (1/(2*d)) := by
        unfold c
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*K^(1-q))]
        congr 1
        field_simp
      rw [ec]
      ac_rfl
    _ ≤ _ := mul_le_mul_right (biased_cap_lower hm hn hd hr hG sub) _

theorem cut_mass_tail_conditional (hm : Martingale (ratio X Y d) F P)
    (hn : ∀ᵐ w ∂P, ∀ t, 0 ≤ ratio X Y d t w) (hi : ∀ᵐ w ∂P, ratio X Y d 0 w = 1)
    (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂P, IsCadlag (massDifference X Y w))
    (hr : r ≤ 2) (hK : 0 < K) (hd : 0 < d) (hq : 1 < q)
    (mom : ∀ᵐ w ∂P, massDifference X Y w r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) w ≤ L) :
    ∀ᵐ w ∂Bias.law P (ratio X Y d) 2, w ∈ massCap X Y r B →
      condLExp (F r) (Bias.law P (ratio X Y d) 2)
        ((massExceeds X Y r 2 K).indicator (fun _ => (1:ℝ≥0∞))) w ≤
      ENNReal.ofReal (2*K^(1-q))*L := by
  let Q := Bias.law P (ratio X Y d) 2
  letI : IsProbabilityMeasure Q := Bias.probability hm hn hi 2
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨E,em,eread⟩ := massExceeds_countable ad cad hr
  have me := F.le 2 _ em
  let C := massCap X Y r B
  have mc : MeasurableSet[F r] C := massCap_meas ad
  let U := condLExp (F r) Q (E.indicator (fun _ => (1:ℝ≥0∞)))
  have mu : Measurable[F r] U := measurable_condLExp _ _ _
  let R := ENNReal.ofReal (2*K^(1-q))*L
  have ev : C.indicator U ≤ᵐ[Q.trim (F.le r)] fun _ => R := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (mu.indicator mc)
    intro G hG _
    rw [setLIntegral_indicator mc,setLIntegral_const,trim_measurableSet_eq (F.le r) hG]
    unfold U
    rw [setLIntegral_condLExp_trim (F.le r) Q _ (mc.inter hG),lintegral_indicator me,
      setLIntegral_const,one_mul,Measure.restrict_apply me,inter_comm E]
    exact (biased_tail_event hm hn hr hK hd hq mom (mc.inter hG) inter_subset_left me eread).trans
      (mul_le_mul_right (measure_mono inter_subset_right) _)
  have same : (massExceeds X Y r 2 K).indicator (fun _ => (1:ℝ≥0∞)) =ᵐ[Q]
      E.indicator (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [eread.filter_mono ac.ae_le] with w hw
    by_cases hx : w ∈ massExceeds X Y r 2 K
    · simp [hx,hw.mp hx]
    · have hy : w ∉ E := fun ht => hx (hw.mpr ht)
      simp [hx,hy]
  filter_upwards [ae_le_of_ae_le_trim ev,condLExp_congr_ae (mΩ := F r) same] with w hw eq hcap
  rw [eq]
  simpa only [C,indicator_of_mem hcap] using hw

end Unified.Local16
#print axioms Unified.Local16.cut_mass_tail_conditional
