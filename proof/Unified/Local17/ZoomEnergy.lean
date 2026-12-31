import Unified.Local17.SpatialTest

/-! Exact pathwise energy transform. The expression is in ENNReal and
does not require a global second moment of the solution. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}

open Gaussian

variable {G H : ℝ≥0 → Ω → ℝ → ℝ} {c x : ℝ}

omit m in
theorem spatial_energy (hT : 0 < T)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z))
    (w : Ω) {s : ℝ} (hs : 0 ≤ s) :
    spatialEnergy G w s = ‖c^2‖ₑ * (ENNReal.ofReal (Real.sqrt T)⁻¹ *
      spatialEnergy H w ((T:ℝ)*s)) := by
  have hr := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have me : MeasurableEmbedding (fun y : ℝ => y*Real.sqrt T+x) :=
    ((Homeomorph.mulRight₀ _ hr.ne').trans (Homeomorph.addRight x)).measurableEmbedding
  let f := fun z : ℝ => ‖H (T*s.toNNReal) w z ^ 2‖ₑ
  have a := me.lintegral_map (μ:=volume) f
  rw [Rescale.reverseVolume hr x,lintegral_smul_measure] at a
  rw [spatialEnergy,spatialEnergy,time_coe T hs,show
    ENNReal.ofReal (Real.sqrt T)⁻¹ * (∫⁻ z, f z) = _ from a,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro y
  simp only [e,mul_pow,eNorm_mul,f,add_comm x,mul_comm (Real.sqrt T)]

omit m in
theorem energy (hT : 0 < T)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z))
    (t : ℝ≥0) (w : Ω) :
    pathEnergy G t w = ‖c^2‖ₑ * (ENNReal.ofReal (Real.sqrt T)⁻¹ *
      (ENNReal.ofReal (T:ℝ)⁻¹ * pathEnergy H (T*t) w)) := by
  have ht := NNReal.coe_pos.mpr hT
  have me : MeasurableEmbedding (fun y : ℝ => (T:ℝ)*y) :=
    (Homeomorph.mulLeft₀ _ ht.ne').measurableEmbedding
  have b : (fun y : ℝ => (T:ℝ)*y) ⁻¹' Ioc 0 ((T*t:ℝ≥0):ℝ) = Ioc 0 (t:ℝ) := by
    ext y; simp [mem_Ioc,mul_pos_iff_of_pos_left ht,mul_le_mul_iff_right₀ ht]
  have a := me.lintegral_map (μ:=volume.restrict (Ioc 0 (t:ℝ))) (spatialEnergy H w)
  have eq := Measure.restrict_map (μ:=volume) me.measurable
    (measurableSet_Ioc (a:=0) (b:=((T*t:ℝ≥0):ℝ)))
  rw [b,Real.map_volume_mul_left ht.ne',abs_of_pos (inv_pos.mpr ht),Measure.restrict_smul] at eq
  rw [← eq,lintegral_smul_measure] at a
  simp only [smul_eq_mul] at a
  rw [pathEnergy,pathEnergy,a,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (by finiteness)]
  exact setLIntegral_congr_fun measurableSet_Ioc fun _ hs => spatial_energy hT e w hs.1.le

theorem local_energy (hT : 0 < T)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z))
    (l : LocallySquareIntegrable P H) : LocallySquareIntegrable P G := by
  intro t
  filter_upwards [l (T*t)] with w hw
  rw [energy hT e]
  exact ENNReal.mul_ne_top (by finiteness)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw))

omit m in
theorem spatial_integrand (hT : 0 < T) (k γ x : ℝ) (f : ℝ → ℝ) (u : Paths.Field Ω)
    (t : ℝ≥0) (w : Ω) (z : ℝ) :
    integrand γ (field T k x u) (fun p => f p.2) t w z =
      ((T:ℝ)^(-k))^γ * integrand γ u (fun p => pullTest T x f p.2)
        (T*t) w (x+Real.sqrt T*z) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  simp only [integrand,field_coe hT,pullTest,add_sub_cancel_left,inv_mul_cancel_left₀ hs.ne',
    Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (NNReal.coe_nonneg _)]
  ring

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.spatial_energy
#print axioms Unified.Local17.Zoom.spatial_energy
#check Unified.Local17.Zoom.energy
#print axioms Unified.Local17.Zoom.energy
#check Unified.Local17.Zoom.local_energy
#print axioms Unified.Local17.Zoom.local_energy
#check Unified.Local17.Zoom.spatial_integrand
#print axioms Unified.Local17.Zoom.spatial_integrand
