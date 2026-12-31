import DF5Decay

/-! Off-box and compact estimates with uniform constants.  The two
    hypotheses in the stable branch concern a single low height and
    the conditional compact occupation after restart. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


universe w
variable {j : Driver} {α γ ρ b : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

theorem off_windows (ha : 1 < j.order) (ha' : j.order ≤ 2)
    (hg : 1/j.order ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (lin : WindowLinear.{w} j γ b) (low : WindowLow.{w} j γ b) :
    UniformOff.{w} j γ b ρ Φ := by
  have hα := zero_lt_one.trans ha
  obtain ⟨A,pA,clock⟩ := clock_windows (ρ := ρ) (Φ := Φ) ha hg hg' hb lin
  obtain ⟨C,pC,decay⟩ := window_decay (ρ := ρ) (Φ := Φ) ha ha' hg hg' hb low
  intro ε he
  obtain ⟨L,pL,target⟩ := mixedTail heatControlPos (show 0 < A * C^(1/j.order) by positivity) he
  refine ⟨L,pL,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  filter_upwards [clock c h hh hu l hl x,decay c h hh hu l hl x,
    heat_windows (ρ := ρ) (Φ := Φ) lin c h hh hu l hl x] with w cw dw mw
  let r := readAt Q G Φ X Y u v j.order γ b (SHEClosed.Joint.scaling j.order γ) ρ h l x w
  have one (N : FiniteMeasure ℝ)
      (mx : max r.signed 0 ≤ heatControl * mixedMoment N)
      (dx : r.clock ≤ C * (1 + heatMoment N 1)^(-10*j.order)) (out : ¬ inBox L N) :
      max r.signed 0 ≤ ε * wide D₀ N := by
    have z := heatMomentNonneg N 1
    apply target _ _ _ z (heatMomentNonneg N D₀) mx _ out
    refine cw.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dw.1 dx
      (by positivity : 0 ≤ 1/j.order)) pA.le).trans_eq ?_)
    rw [Real.mul_rpow pC.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + heatMoment N 1),
      show -10*j.order*(1/j.order) = (-10:ℝ) by field_simp, mul_assoc]
  intro miss
  by_cases hit : inBox L r.left
  · have out : ¬ inBox L r.right := fun h => miss ⟨hit,h⟩
    exact (one r.right mw.2 dw.2.2 out).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (wideNonneg r.left D₀)) he.le)
  · exact (one r.left mw.1 dw.2.1 hit).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (wideNonneg r.right D₀)) he.le)

theorem white_sign (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{w} hg) (SHEClosed.Joint.scaling 2 γ) ρ Φ) :
    EveryWindow.{w} .white γ b ρ Φ (fun r => 0 ≤ r.loss) := by
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨W,hx,hy⟩ := c
  exact loss_nonneg hx.paths hy.paths spec.meas spec.dom (white_marginal hx spec)
    (white_marginal hy spec) hh hl x

theorem jump_sign (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{w} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) ρ Φ) :
    EveryWindow.{w} (.jump a) γ b ρ Φ (fun r => 0 ≤ r.loss) := by
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨D,hx,hy⟩ := c
  exact loss_nonneg hx.paths hy.paths spec.meas spec.dom (jump_marginal hx spec)
    (jump_marginal hy spec) hh hl x

theorem white_uniform (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{w} hg) (SHEClosed.Joint.scaling 2 γ) ρ Φ)
    (hb : 0 < b) (lin : WindowLinear.{w} .white γ b) (low : WindowLow.{w} .white γ b)
    (rig : UniformRigid.{w} .white γ b ρ Φ) : UniformLocal.{w} .white γ b ρ Φ := by
  have ha : 1 < Driver.white.order := by norm_num [Driver.order]
  have ha' : Driver.white.order ≤ 2 := le_rfl
  exact uniform_local ha hg.1 hg.2 hb (white_sign hg spec)
    (clock_windows ha hg.1 hg.2 hb lin) (off_windows ha ha' hg.1 hg.2 hb lin low) rig

theorem jump_uniform (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{w} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) ρ Φ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (rig : UniformRigid.{w} (.jump a) γ (cutoff a) ρ Φ) :
    UniformLocal.{w} (.jump a) γ (cutoff a) ρ Φ := by
  have ha : 1 < (Driver.jump a).order := a.property.1
  have ha' : (Driver.jump a).order ≤ 2 := a.property.2.le
  have hb := cutoff_pos a
  have lin := jump_windows.{w} a γ
  exact uniform_local ha hg.1 hg.2 hb (jump_sign a hg spec)
    (clock_windows ha hg.1 hg.2 hb lin) (off_windows ha ha' hg.1 hg.2 hb lin low) rig

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.off_windows
#print axioms CriticalGeometry.DF5.off_windows
#check @CriticalGeometry.DF5.white_sign
#print axioms CriticalGeometry.DF5.white_sign
#check @CriticalGeometry.DF5.jump_sign
#print axioms CriticalGeometry.DF5.jump_sign
#check @CriticalGeometry.DF5.white_uniform
#print axioms CriticalGeometry.DF5.white_uniform
#check @CriticalGeometry.DF5.jump_uniform
#print axioms CriticalGeometry.DF5.jump_uniform
