import Unified.AbsorbedSpectral.Extend
import Unified.Local17.ZoomRescaled

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
universe v

attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic
variable {i : Option Stable.Index} {γ : ℝ} {T : ℝ≥0}

theorem RawPair.scaled_common (w : RawPair.{v} i γ) (hT : 0 < T) :
    let k := powerIndex (orderedAlpha i) γ
    sameWeakDriver i γ w.P (Zoom.changed w.F hT)
      (focus T k 0 w.μ) (focus T k 0 w.ν)
      (Zoom.process T k 0 w.X) (Zoom.process T k 0 w.U)
      (Zoom.field T k 0 w.u) (Zoom.field T k 0 w.v) := by
  cases i with
  | none =>
    obtain ⟨W,hx,hy⟩ := w.common
    exact ⟨Zoom.noise W hT 0,(Zoom.white_rescaled hT 0 hx).1,(Zoom.white_rescaled hT 0 hy).1⟩
  | some a =>
    obtain ⟨D,hx,hy⟩ := w.common
    exact ⟨Zoom.Jump.scaledPRM D hT 0,(Zoom.stable_rescaled hT 0 hx).1,(Zoom.stable_rescaled hT 0 hy).1⟩

/-- Both entire original paths are rescaled from zero by the same
admissible noise and the same time-changed original filtration. -/
def RawPair.scaled (w : RawPair.{v} i γ) (hT : 0 < T) : RawPair.{v} i γ :=
  let k := powerIndex (orderedAlpha i) γ
  ⟨w.Ω,w.P,Zoom.changed w.F hT,focus T k 0 w.μ,focus T k 0 w.ν,
    Zoom.process T k 0 w.X,Zoom.process T k 0 w.U,
    Zoom.field T k 0 w.u,Zoom.field T k 0 w.v,w.scaled_common hT⟩

theorem remaining_time (r : ℝ≥0) (hr : r < 1) (δ : ℝ≥0) (hd : δ < 1) :
    let h := 1-r
    h*(r/h+δ) = r+h*δ ∧ (h:ℝ)*(1-(δ:ℝ)) = 1-((r+h*δ : ℝ≥0):ℝ) := by
  dsimp
  have hh := tsub_pos_of_lt hr
  refine ⟨by rw [mul_add,mul_div_cancel₀ _ hh.ne'],?_⟩
  push_cast
  rw [NNReal.coe_sub (le_of_lt hr),NNReal.coe_one]
  ring

theorem cut_zoom_eq {Ω : Type*} (X : Paths.Process Ω) (k : ℝ) (r : ℝ≥0) (hr : r < 1) (a : Ω) :
    Zoom.process (1-r) k 0 X (r/(1-r)) a = zoomed k (r:ℝ) X a := by
  unfold Zoom.process zoomed
  rw [mul_div_cancel₀ _ (tsub_pos_of_lt hr).ne',Real.toNNReal_coe,
    NNReal.coe_sub hr.le,NNReal.coe_one]

theorem terminal_zoom_eq {Ω : Type*} (X : Paths.Process Ω) (k : ℝ)
    (r : ℝ≥0) (hr : r < 1) (δ : ℝ≥0) (hd : δ < 1) (a : Ω) :
    focus (1-(δ:ℝ)) k 0 (Zoom.process (1-r) k 0 X (r/(1-r)+δ) a) =
      zoomed k ((r+(1-r)*δ : ℝ≥0):ℝ) X a := by
  obtain ⟨he,hw⟩ := remaining_time r hr δ hd
  unfold Zoom.process zoomed
  have hd' : (δ:ℝ) < 1 := by exact_mod_cast hd
  rw [he,focus_mul (sub_pos.mpr hd')
    (NNReal.coe_pos.mpr (tsub_pos_of_lt hr)),hw,Real.toNNReal_coe]

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.RawPair.scaled_common
#print axioms Unified.AbsorbedSpectral.terminal_zoom_eq
