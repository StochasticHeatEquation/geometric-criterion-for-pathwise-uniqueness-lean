import Unified.Local17.ActualSpectral

/-! The descent probability at 1-b is the lower tail of an actual
integrable martingale on the solution's original space. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical
open Poles

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ b d : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem white_drop (sol : Gaussian.Solution W γ μ X u) (hb : b ∈ Ioo (0:ℝ) 1) :
    let T := (1-b).toNNReal
    let H := Gaussian.integrand γ u (Mild.onTime T (MildKernel.φ 1 0))
    ∃ (h : PredictableField F H) (l : LocallySquareIntegrable P H),
      let M := fun t ω => Real.sqrt 2 * localIntegral W h l t ω
      Martingale M F P ∧ Integrable (M T) P ∧ (∫ ω, M T ω ∂P) = 0 ∧
      down (Shift.whiteKernel.{v} sol.admissible) b μ =
        P.real {ω | M T ω ≤ -(moment μ 1)/2} := by
  let T := (1-b).toNNReal
  have ht : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hb.2)
  have e : (T:ℝ)+b=1 := by
    rw [show (T:ℝ) = 1-b from Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_add_cancel]
  obtain ⟨h,l,r⟩ := white_down sol hb
  have m1 := pole_martingale sol ht hb.1 0
  unfold poleField at m1
  rw [e] at m1
  have m2 := (m1 h l).smul (Real.sqrt 2)
  have init : (Real.sqrt 2 • localIntegral W h l) 0 =ᵐ[P] 0 := by
    rw [Pi.smul_apply,(localIntegral_spec W h l).2.1,smul_zero]
  obtain ⟨i,c⟩ := pole_center m2 init T
  exact ⟨h,l,m2,i,c,r⟩

theorem jump_drop (sol : Stable.LocalSolution D γ μ X u) (hb : b ∈ Ioo (0:ℝ) 1) :
    let T := (1-b).toNNReal
    ∃ I, Stable.Compensated D (Stable.timeMarkField γ u (Mild.onTime T (MildKernel.φ 1 0))) I ∧
      Martingale I F P ∧ Integrable (I T) P ∧ (∫ ω, I T ω ∂P) = 0 ∧
      down (Shift.jumpKernel.{v} (b:=a) sol.admissible) b μ =
        P.real {ω | I T ω ≤ -(moment μ 1)/2} := by
  let T := (1-b).toNNReal
  have ht : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hb.2)
  have e : (T:ℝ)+b=1 := by
    rw [show (T:ℝ) = 1-b from Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_add_cancel]
  obtain ⟨I,hi,r⟩ := jump_down sol hb
  have h' : Stable.Compensated D (Stable.timeMarkField γ u
      (Mild.onTime T (MildKernel.φ ((T:ℝ)+b) 0))) I := by rw [e]; exact hi
  have m1 := jump_pole_martingale sol ht hb.1 0 h'
  obtain ⟨i,c⟩ := pole_center m1 (jump_pole_zero h') T
  exact ⟨I,hi,m1,i,c,r⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.white_drop
#print axioms Unified.Local17.Physical.white_drop
#check Unified.Local17.Physical.jump_drop
#print axioms Unified.Local17.Physical.jump_drop
