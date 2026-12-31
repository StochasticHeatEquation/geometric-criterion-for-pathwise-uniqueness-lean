import Unified.Local16.BiasPrefixProb
import Unified.Local16.WeakBiasedPrefixActual
import Unified.Local16.WeakMassTightActual
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

theorem start_mass_gap {μ ν : FiniteMeasure ℝ} {pi0 : Measure ℝ} [IsProbabilityMeasure pi0]
    {d : ℝ} (hd : 0 < d) (starts : (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0) :
    (μ.mass : ℝ)-(ν.mass : ℝ)=d := by
  have h := congrArg (fun z : Measure ℝ => z univ) starts
  rw [← FiniteMeasure.ennreal_mass,Measure.add_apply,← FiniteMeasure.ennreal_mass,Measure.smul_apply,
    smul_eq_mul,measure_univ,mul_one] at h
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hd.le] at e
  simp only [ENNReal.coe_toReal] at e
  linarith

theorem small_mass_eventual {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, C*(prefixScale J : ℝ)^a < 1 := by
  have p : 0 ≤ (1/2:ℝ)^a := Real.rpow_nonneg (by norm_num) _
  have p' : (1/2:ℝ)^a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one p p').const_mul C
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨N,fun J hJ => ?_⟩
  have e : (prefixScale J : ℝ)^a = ((1/2:ℝ)^a)^J := by
    unfold prefixScale
    push_cast
    rw [← inv_pow,show (2:ℝ)⁻¹=1/2 by norm_num,← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
      mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast]
  rw [e]
  exact hN J hJ

theorem prefix_start_height_bound {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {Y : Paths.Process Ω} {μ : FiniteMeasure ℝ} {J : ℕ} {k C : ℝ}
    (ac : Q ≪ P) (hy : ∀ᵐ w ∂P, Y 0 w = μ) (hC : 0 ≤ C)
    (heat : ∀ s ∈ Icc (prefixScale J : ℝ) 1, heatPair μ (100*s) ≤ ENNReal.ofReal (C*s^k)) :
    ∀ᵐ w ∂Q, ∀ i ≤ J, biasLowHeight Y J k i 0 w ≤ 2*C := by
  filter_upwards [hy.filter_mono ac.ae_le] with w hw i hi
  apply biasLowHeight_initial hw hC (heat _ _)
  refine ⟨by exact_mod_cast prefixScale_antitone hi,?_⟩
  have h : prefixScale i ≤ prefixScale 0 := prefixScale_antitone (Nat.zero_le i)
  simpa [prefixScale] using (NNReal.coe_le_coe.mpr h)

theorem mass_tight_to_cut {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X Y : Paths.Process Ω} {B ε : ℝ} (hε : 0 ≤ ε) {J : ℕ}
    (h : Q (massExceeds X Y 0 2 B) ≤ ENNReal.ofReal ε) :
    Q.real (massExceeds X Y 0 (prefixTime J 0) B) ≤ ε := by
  have hm : massExceeds X Y 0 (prefixTime J 0) B ⊆ massExceeds X Y 0 2 B := by
    rintro w ⟨t,ht,hM⟩
    exact ⟨t,⟨ht.1,ht.2.trans ((prefixTime_le_one J 0).trans (by norm_num))⟩,hM⟩
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hm).trans h)
  rwa [ENNReal.toReal_ofReal hε] at h'

theorem mass_tight_to_v0 {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X Y : Paths.Process Ω} {B ε : ℝ} (hε : 0 ≤ ε) {J : ℕ}
    (h : Q (massExceeds X Y 0 2 B) ≤ ENNReal.ofReal ε) :
    Q.real {w | B < massDifference X Y w (prefixTime J 0)} ≤ ε := by
  refine (measureReal_mono ?_).trans (mass_tight_to_cut hε (J := J) h)
  intro w hw
  exact ⟨_,⟨zero_le,le_rfl⟩,hw⟩

end Unified.Local16
#print axioms Unified.Local16.start_mass_gap
#print axioms Unified.Local16.small_mass_eventual
#print axioms Unified.Local16.prefix_start_height_bound
