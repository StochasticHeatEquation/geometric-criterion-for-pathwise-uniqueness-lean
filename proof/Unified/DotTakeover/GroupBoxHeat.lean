import Unified.DotTakeover.GroupBoxClock
open MeasureTheory Set SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxClock
open SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {a γ k C L H t R x z η : ℝ} {T : ℝ≥0} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

def peak (L t R : ℝ) := wide L R * t^(-(1/2:ℝ))

theorem peak_nonneg (L R : ℝ) (ht : 0 < t) : 0 ≤ peak L t R :=
  mul_nonneg (wide_nonneg _ _) (Real.rpow_nonneg ht.le _)

theorem heat_peak (hL : mass μ ≤ L) (ht : 0 < t) (ht' : t ≤ 2) (hx : |x| ≤ R) :
    HeatStart.evolve μ t x ≤ peak L t R := by
  have hx' : x^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  exact (wide_envelope hL ht ht' x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx' (by norm_num)))
      (by positivity)) (by positivity))

def heatCost (L t R : ℝ) := 2 * √2 / √t * (peak L (2*t) R + peak L (2*t) R)

theorem heatCost_nonneg (L R : ℝ) (ht : 0 < t) : 0 ≤ heatCost L t R := by
  have h := peak_nonneg L R (by positivity : 0 < 2*t)
  unfold heatCost
  positivity

theorem heat_difference (hL : mass μ ≤ L) (ht : 0 < t) (ht' : t ≤ 1) (hH : H ≤ 1)
    (hx : |x| ≤ R) (hz : |z| ≤ R) (hd : |x-z| ≤ 1) :
    |HeatStart.evolve μ t x - HeatStart.evolve μ t z| ≤ heatCost L t R * |x-z|^H := by
  have ht₂ : 0 < 2*t := by positivity
  have ht₃ : 2*t ≤ 2 := by linarith
  have ix := HeatStart.slice_integrable μ ht x
  have iz := HeatStart.slice_integrable μ ht z
  have ix' := HeatStart.slice_integrable μ ht₂ x
  have iz' := HeatStart.slice_integrable μ ht₂ z
  let A := 2 * √2 * min 1 (|x-z| / √t)
  have ha : 0 ≤ A := by unfold A; positivity
  have hδ : |x-z| ≤ |x-z|^H := by
    simpa using Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) hd hH
      (fun _ heq => (one_ne_zero heq).elim)
  have hA : A ≤ 2 * √2 * (|x-z|^H / √t) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (div_le_div_of_nonneg_right hδ (by positivity))) (by positivity)
  have hsum := add_le_add (heat_peak hL ht₂ ht₃ hx) (heat_peak hL ht₂ ht₃ hz)
  have hp := peak_nonneg L R ht₂
  unfold HeatStart.evolve
  rw [← integral_sub ix iz]
  apply le_trans abs_integral_le_integral_abs
  refine (integral_mono (ix.sub iz).abs ((ix'.add iz').const_mul A)
    (fun y => diff_point ht y)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add ix' iz']
  refine (mul_le_mul_of_nonneg_left hsum ha).trans
    ((mul_le_mul_of_nonneg_right hA (add_nonneg hp hp)).trans_eq ?_)
  unfold heatCost
  ring

theorem profile_first (ht : 0 < T) (hc : 0 ≤ C)
    (ix : Integrable (fun ω => (profile X ht x ω : ℝ)) P)
    (iz : Integrable (fun ω => (profile X ht z ω : ℝ)) P)
    (hn : eLpNorm (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) 1 P ≤
      ENNReal.ofReal (C * |x-z|^H))
    (hd : |HeatStart.evolve μ T x - HeatStart.evolve μ T z| ≤ heatCost L T R * |x-z|^H) :
    (∫ ω, |(profile X ht x ω : ℝ) - profile X ht z ω| ∂P) ≤
      (C + heatCost L T R) * |x-z|^H := by
  let d := HeatStart.evolve μ T x - HeatStart.evolve μ T z
  have ht' := NNReal.coe_pos.mpr ht
  have hp := heatCost_nonneg L R ht'
  have hm : AEStronglyMeasurable (fun ω => (profile X ht x ω : ℝ) - profile X ht z ω) P :=
    (ix.sub iz).aestronglyMeasurable
  have hn' : eLpNorm (fun ω => (profile X ht x ω : ℝ) - profile X ht z ω) 1 P ≤
      ENNReal.ofReal ((C + heatCost L T R) * |x-z|^H) := by
    have he : (fun ω => (profile X ht x ω : ℝ) - profile X ht z ω) =
        (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) + (fun _ => d) := by
      ext ω
      simp only [Pi.add_apply,noisePart,d]
      ring
    rw [he]
    refine (eLpNorm_add_le le_rfl).trans ((add_le_add hn le_rfl).trans ?_)
    rw [eLpNorm_const' _ one_ne_zero ENNReal.one_ne_top,measure_univ,ENNReal.one_rpow,mul_one,
      add_mul,ENNReal.ofReal_add (by positivity) (by positivity),Real.eNorm_eq_ofReal_abs]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hd)
  rw [eLpNorm_one_eq_lintegral_eNorm hm] at hn'
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn'
  rw [← integral_norm_eq_lintegral_eNorm hm,ENNReal.toReal_ofReal (by positivity)] at h
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using h

end SHEClosed.Actual.BoxClock
#print axioms SHEClosed.Actual.BoxClock.heat_difference
#print axioms SHEClosed.Actual.BoxClock.profile_first
