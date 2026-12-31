import Unified.AbsorbedSpectral.Uniform
import Unified.DotTakeover.GroupBoxCoordinate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
open SHEClosed.Actual
universe v
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic

variable {i : Option Stable.Index} {γ k s : ℝ} {Φ : FM → ℝ}

theorem spectral_le_one_Y (h : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ) (μ : FM) :
    |Φ μ| ≤ 1+moment μ 128 := by
  rw [abs_of_nonneg (h μ).1]
  refine (h μ).2.trans ?_
  unfold wide
  have hz : 0 ≤ moment μ 1 := integral_nonneg fun _ => heatKernel_nonneg _ _
  have hy : 0 ≤ moment μ 128 := integral_nonneg fun _ => heatKernel_nonneg _ _
  have hb := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1:ℝ) ≤ 1+moment μ 1)
    (by norm_num : (-8:ℝ) ≤ 0)
  apply (mul_le_of_le_one_right (Real.rpow_nonneg hy _) hb).trans
  by_cases hu : moment μ 128 ≤ 1
  · exact (Real.rpow_le_rpow hy hu (by norm_num)).trans_eq (Real.one_rpow _) |>.trans
      (by linarith)
  · exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu) (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)).trans (by linarith)

theorem raw_zoom_mean (w : RawPair.{v} i γ) (hs : s ∈ Ioo (0:ℝ) 1) (k : ℝ) (j : Fin 2) :
    let X := pairVec w.X w.U j
    let μ := pairVec w.μ w.ν j
    Integrable (fun a => moment (zoomed k s X a) 128) w.P ∧
      (∫ a, moment (zoomed k s X a) 128 ∂w.P) =
      (1-s)^(-k) * moment μ (1+127*(1-s)) := by
  have ht : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
  have hb : 0 < (1-s : ℝ).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hs.2)
  have he : (s.toNNReal:ℝ) + ((1-s:ℝ).toNNReal:ℝ) = 1 := by
    rw [Real.coe_toNNReal _ hs.1.le,Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le)]
    ring
  have probe : BoxTight.Probe w.P (pairVec w.X w.U j) (pairVec w.μ w.ν j) s.toNNReal := by
    intro T hT
    cases i with
    | none =>
      let sol := PairDriver.white_spec w j
      exact ⟨((gaussian_terminal sol (ht.trans hT)).2 0).1.before _ hT,gaussian_before sol hT 0⟩
    | some a =>
      let sol := PairDriver.jump_spec w j
      exact ⟨((stable_terminal sol (ht.trans hT)).2 0).1.before _ hT,stable_before sol hT 0⟩
  have h := BoxTight.zoom_expectation probe hb he k
  simpa only [BoxTight.state,zoomed,Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le)] using h

theorem raw_value_integrable (w : RawPair.{v} i γ) (hs : s ∈ Ioo (0:ℝ) 1)
    (mΦ : Measurable Φ) (hΦ : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (j : Fin 2) :
    Integrable (fun a => Φ (zoomed k s (pairVec w.X w.U j) a)) w.P := by
  obtain ⟨a,b⟩ := w.adapted
  have hm : Measurable (fun a => zoomed k s (pairVec w.X w.U j) a) := by
    fin_cases j
    · exact (focus_meas _ _ _).comp a.measurable
    · exact (focus_meas _ _ _).comp b.measurable
  have hY := (raw_zoom_mean w hs k j).1
  refine ((integrable_const (1:ℝ)).add hY).mono' (mΦ.comp hm).aestronglyMeasurable ?_
  exact ae_of_all _ fun a => spectral_le_one_Y hΦ _

theorem raw_error_integrable (w : RawPair.{v} i γ) (hs : s ∈ Ioo (0:ℝ) 1)
    (mΦ : Measurable Φ) (hΦ : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (c : ℝ) :
    Integrable (fun a => |Φ (zoomed k s w.X a) - c*Φ (zoomed k s w.U a)|) w.P := by
  have h1 := raw_value_integrable (k:=k) w hs mΦ hΦ hg 0
  have h2 := raw_value_integrable (k:=k) w hs mΦ hΦ hg 1
  exact (h1.sub (h2.const_mul c)).abs

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.raw_zoom_mean
#print axioms Unified.AbsorbedSpectral.raw_error_integrable
