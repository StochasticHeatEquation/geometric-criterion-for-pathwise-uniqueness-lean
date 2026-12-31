import L16R5.DF5R4Magnitude

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open SHEUnified.Group11.Fibre.DF5
open Unified.Local17
set_option maxHeartbeats 1800000
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {j : Driver}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {k h γ ρ : ℝ} {x : ℝ} {Φ : FiniteMeasure ℝ → ℝ}


theorem affine_upper {f : ℝ × ℝ → ℝ} (hf : reg4 f) (n : ℕ) :
    (∫ p, f (look4 p) ∂rectM 0 1 (-(n:ℝ)) n) ≤
      402*Real.sqrt 402 * ∫ p, f p ∂rectM 0 (401/402) (-(n:ℝ)) n := by
  have e := affine_rect hf (by norm_num : (0:ℝ) ≤ 1) (by linarith [Nat.cast_nonneg (α:=ℝ) n] :
    -(n:ℝ) ≤ n) (by norm_num : (0:ℝ) < 1/402)
    (by positivity : 0 < (Real.sqrt 402)⁻¹) (400/402) 0
  unfold look4
  rw [e,inv_inv,one_div,inv_inv]
  have hs : (Real.sqrt 402)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by norm_num))
  have h := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n) hs
  refine mul_le_mul_of_nonneg_left (mono_rect hf (by norm_num) (by norm_num) ?_ ?_) (by positivity)
  · rw [zero_add,mul_neg]
    exact neg_le_neg h
  · rwa [zero_add]

def slabC (k γ : ℝ) := stretch k γ * (402 * Real.sqrt 402)

theorem slabC_pos (k γ : ℝ) : 0 < slabC k γ :=
  mul_pos (stretch_pos k γ) (by positivity)

theorem scaled_band (hh : 0 < h) (k γ x : ℝ)
    {G : Filtration ℝ≥0 m}
    (pu : Paths.PredictableField G.predictable (Zoom.field (τ₄ h) k x u))
    (pv : Paths.PredictableField G.predictable (Zoom.field (τ₄ h) k x v))
    (n : ℕ) (ω : Ω) :
    band u v γ k h (400*h) x n ω ≤
      slabC k γ * ∫ p, raw4 (Zoom.field (τ₄ h) k x u) (Zoom.field (τ₄ h) k x v)
        γ ω p ∂rectM 0 (401/402) (-(n:ℝ)) n := by
  let f := raw4 (Zoom.field (τ₄ h) k x u) (Zoom.field (τ₄ h) k x v) γ ω
  have hf : reg4 f := raw_reg pu pv γ ω
  have hm : Measurable look4 := by unfold look4; fun_prop
  have hg : reg4 (f ∘ look4) := ⟨hf.1.comp hm,fun p => hf.2 _⟩
  rw [band,bandIntegral,slab_rect,slabC,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (affine_upper hf n) (stretch_pos k γ).le)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun _ => le_min zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))
    ((rect_int hg 0 1 (-(n:ℝ)) n).const_mul _) ?_
  have ha : ∀ᵐ p ∂rectM 0 1 (-(n:ℝ)) n, 0 ≤ p.1 := by
    unfold rectM
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    exact hp.1.1
  filter_upwards [ha] with p hp
  simp only [cappedDifference,scaled_height hh _ _ _ _ p hp,f,raw4]
  exact stretch_cap _ _ k γ

theorem scale_occ (c : Coupled j P F γ μ ν X Y u v) (hh : 0 < h) (x : ℝ) (n : ℕ) :
    let k := SHEClosed.Joint.scaling j.order γ
    (∫ z, band u v γ k h (400*h) x n z ∂P) ≤
      slabC k γ * unitOccupation P (Zoom.field (τ₄ h) k x u) (Zoom.field (τ₄ h) k x v) γ n := by
  let k := SHEClosed.Joint.scaling j.order γ
  have a := coupled_paths (scale_both c hh x)
  have pu := a.1.predictable
  have pv := a.2.predictable
  dsimp only
  rw [raw_occ pu pv,← integral_const_mul]
  refine integral_mono_of_nonneg ?_
    ((raw_int (P:=P) pu pv γ _ _ _ _).const_mul _) (ae_of_all _ (scaled_band hh k γ x pu pv n))
  exact ae_of_all _ fun _ => integral_nonneg
    (fun _ => le_min zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.affine_upper
#print axioms CriticalGeometry.DF5.affine_upper
#check @CriticalGeometry.DF5.slabC_pos
#print axioms CriticalGeometry.DF5.slabC_pos
#check @CriticalGeometry.DF5.scaled_band
#print axioms CriticalGeometry.DF5.scaled_band
#check @CriticalGeometry.DF5.scale_occ
#print axioms CriticalGeometry.DF5.scale_occ
