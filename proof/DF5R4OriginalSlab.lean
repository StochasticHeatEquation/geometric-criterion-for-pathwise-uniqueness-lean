import L16R5.DF5R4Positive
import DF5R4Marginal

/-! Physical-parameter normalization and exact grid projection.
The two single-field solutions always keep their original common driver. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Zoom
open CriticalGeometry.DF5 SHEUnified.Group11.Fibre.DF5
set_option maxHeartbeats 350000

universe w r
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {j : CriticalGeometry.DF5.Driver} {h k γ ρ b : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

theorem slab_constant (hk : 0 ≤ k) (hg : 0 ≤ γ) :
    slabC k γ = (402:ℝ)^(3/2+k*γ) := by
  have hk' : (1:ℝ) ≤ (402:ℝ)^k := Real.one_le_rpow (by norm_num) hk
  have hγ : (1:ℝ) ≤ ((402:ℝ)^k)^γ := Real.one_le_rpow hk' hg
  rw [slabC,stretch,max_eq_right hγ,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 402),
    Real.rpow_add (by norm_num : (0:ℝ)<402),show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add (by norm_num : (0:ℝ)<402),Real.rpow_one,← Real.sqrt_eq_rpow,mul_comm]

theorem rigid_slab_change (c : Coupled j P F γ μ ν X Y u v) (hh : 0 < h)
    (x ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) (n : ℕ)
    (hg : 1/j.order ≤ γ ∧ γ < 1) :
    let k := SHEClosed.Joint.scaling j.order γ
    ∃ p, UnitLaw.{w} j γ ρ Φ (CriticalGeometry.focus 402 k 0 (zoomState μ h k x))
       (CriticalGeometry.focus 402 k 0 (zoomState ν h k x)) n p ∧
      p.1 = expected μ ν Φ k ρ h x (∫ z, future X Y Φ k h x z ∂P) ∧
      (∫ z, band u v γ k h (400*h) x n z ∂P) ≤ (402:ℝ)^(3/2+k*γ) * p.2 := by
  have ha : 1 < j.order ∧ j.order ≤ 2 := by
    cases j with
    | white => norm_num [Driver.order]
    | jump a => exact ⟨a.property.1,a.property.2.le⟩
  have d := ((one_div_pos.mpr (zero_lt_one.trans ha.1)).le.trans hg.1)
  have r := realize_unit c hh x ρ Φ n
  dsimp only at r
  rw [slab_constant (scaling_nonneg ha.1 ha.2 hg.2) d] at r
  exact r

theorem rigid_conditional_slab (c : Coupled j P F γ μ ν X Y u v)
    (rigid : UnitRigid.{r} j γ ρ Φ) (restart : PairRestart.{r,w} j γ b ρ Φ) :
    rigidityInput P F Φ X Y u v γ (SHEClosed.Joint.scaling j.order γ) ρ := by
  intro L hl n η hη
  let k := SHEClosed.Joint.scaling j.order γ
  obtain ⟨R,hr,move⟩ := box_to_spectral hl k
  obtain ⟨m,C,hC,capture⟩ := restart L hl n
  obtain ⟨δ,hδ,s⟩ := epsilon_delta (rigid.2 R hr m) (div_pos hη hC)
  refine ⟨δ,hδ,fun i => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hL
  refine ae_of_all _ fun x => ?_
  have hi : scale i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  filter_upwards [capture c _ (scalePos i) hi l hL x] with ω hω
  intro box loss
  obtain ⟨p,unit,he,hu⟩ := hω box
  have cp : CompactLaw.{r} j γ ρ Φ R m p := ⟨_,_,move _ box.1,move _ box.2,unit⟩
  have upper := s p cp (rigid.1 R hr m p cp) (he.trans_le loss)
  exact hu.trans ((le_div_iff₀' hC).mp upper)

theorem white_slab {W : WhiteNoise P F} (hx : Gaussian.Solution W γ μ X u)
    (hy : Gaussian.Solution W γ ν Y v) (mΦ : Measurable Φ)
    (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ CriticalGeometry.wide 128 ξ)
    (rigid : UnitRigid.{0} .white γ ρ Φ) :
    rigidityInput P F Φ X Y u v γ (SHEClosed.Joint.scaling 2 γ) ρ := by
  have c : Coupled .white P F γ μ ν X Y u v := ⟨W,hx,hy⟩
  have h := rigid_conditional_slab c rigid (white_capture (b:=0) mΦ dom)
  exact h

theorem jump_slab {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hx : Stable.LocalSolution D γ μ X u) (hy : Stable.LocalSolution D γ ν Y v)
    (mΦ : Measurable Φ) (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ CriticalGeometry.wide 128 ξ)
    (rigid : UnitRigid.{w} (.jump a) γ ρ Φ) :
    rigidityInput P F Φ X Y u v γ (SHEClosed.Joint.scaling a.val γ) ρ := by
  have c : Coupled (.jump a) P F γ μ ν X Y u v := ⟨D,hx,hy⟩
  have h := rigid_conditional_slab c rigid (jump_capture a (b:=0) mΦ dom)
  exact h

end Unified.Local17.Zoom

#check @Unified.Local17.Zoom.slab_constant
#print axioms Unified.Local17.Zoom.slab_constant
#check @Unified.Local17.Zoom.rigid_slab_change
#print axioms Unified.Local17.Zoom.rigid_slab_change
#check @Unified.Local17.Zoom.rigid_conditional_slab
#print axioms Unified.Local17.Zoom.rigid_conditional_slab
#check @Unified.Local17.Zoom.white_slab
#print axioms Unified.Local17.Zoom.white_slab
#check @Unified.Local17.Zoom.jump_slab
#print axioms Unified.Local17.Zoom.jump_slab
