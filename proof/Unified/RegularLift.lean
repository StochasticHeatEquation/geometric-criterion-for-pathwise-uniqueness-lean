import Unified.RegularLag

/-! Comparison of the smoothed test energy with a time translate of
the causal convolution. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Shift Clock Gaussian Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {a j q γ : ℝ}

open HeatStart Shift.Endpoint
variable {D T : ℝ≥0} {x z ε δ H : ℝ} {n : ℕ}


def smoothWeight (T : ℝ≥0) (a ε x : ℝ) (p : ℝ × ℝ) :=
  ENNReal.ofReal |onTime T (MildKernel.φ ((T:ℝ)+ε) x) (p.1.toNNReal,p.2) / 1| ^ a

theorem smoothWeight_eq (hTD : T ≤ D) (hε : ε ∈ Ioc (0:ℝ) 1) (a x : ℝ)
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioc (0:ℝ) (T:ℝ)) :
    smoothWeight T a ε x p =
      backwardCut ((D:ℝ)+2) a (((T:ℝ),x) + (ε,0) - p) := by
  have ht : p.1.toNNReal ∈ Ioc 0 T :=
    ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
  have he : (T:ℝ) + ε - p.1 < (D:ℝ) + 2 := by
    linarith [NNReal.coe_le_coe.mpr hTD,hε.2,hp.1]
  simp only [smoothWeight, onTime,indicator_of_mem ht,MildKernel.φ, Real.coe_toNNReal _ hp.1.le,
    div_one,abs_of_nonneg (heatKernel_nonneg _ _),backwardCut,Prod.fst_sub,
    Prod.fst_add,ite_eq_left he,kernel,Prod.snd_sub,Prod.snd_add,add_zero]

theorem smooth_mass (D : ℝ≥0) (ha : 1 ≤ a) (ha2 : a ≤ 2) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ T ≤ D, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x,
      (∫⁻ p, smoothWeight T a ε x p ∂spaceTime T) ≤ K := by
  refine ⟨_,cut_finite (show (0:ℝ) < (D:ℝ)+2 by positivity) ha ha2,
    fun T hT ε hε x => ?_⟩
  rw [Conv.spaceTime_eq]
  refine le_trans (lintegral_mono_ae ?_) ((setLIntegral_le_lintegral _ _).trans_eq
    (lintegral_sub_left_eq_self (cut ((D:ℝ)+2) a) (((T:ℝ),x)+(ε,0))))
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  rw [smoothWeight_eq hT hε a x hp]
  exact backwardCut_le _ _ _

theorem smooth_clock (hT : T ≤ D) (hε : ε ∈ Ioc (0:ℝ) 1) (a x : ℝ) :
    (∫⁻ p, smoothWeight T a ε x p * moment P τ u j p ∂spaceTime T) ≤
      conv (backwardCut ((D:ℝ)+2) a) (source P τ u j D) (((T:ℝ),x)+(ε,0)) := by
  rw [Conv.spaceTime_eq]
  unfold conv
  refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have hd : p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ) := ⟨hp.1,hp.2.trans (NNReal.coe_le_coe.mpr hT)⟩
  rw [source,indicator_of_mem hd,smoothWeight_eq hT hε a x hp]

theorem evolve_mass_le {μ : FiniteMeasure ℝ} {L t : ℝ} (hμ : (μ.mass : ℝ) ≤ L)
    (hδ : 0 < δ) (ht : δ ≤ t) (x : ℝ) : |evolve μ t x| ≤ (Real.sqrt δ)⁻¹ * L := by
  rw [abs_of_nonneg (HeatStart.nonneg _ _ _)]
  have hc : 0 ≤ (Real.sqrt δ)⁻¹ := by positivity
  refine (integral_mono (slice_integrable μ (hδ.trans_le ht) x)
    (integrable_const (Real.sqrt δ)⁻¹) (fun y => ?_)).trans ?_
  · have he := kernel_le (p:=(t,x-y)) hδ zero_le_one ht
    simp only [kernel, ENNReal.rpow_one] at he
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp he
  rw [integral_const, smul_eq_mul, mul_comm, Measure.real,← FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal]
  exact mul_le_mul_of_nonneg_left hμ hc

/-- Centered one-point estimate at smoothing lag ε. -/
def ValueBound (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (ξ : Ω → FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (D : ℝ≥0) (a j q : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ T ≤ D, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x,
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |evolve (X T ω) ε x - evolve (ξ ω) ((T:ℝ)+ε) x| ^ q ∂P) ≤
      C * (1 + ∫⁻ p, smoothWeight T a ε x p * moment P τ u j p ∂spaceTime T)

end Unified.Regular
