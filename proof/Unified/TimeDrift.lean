import Unified.MildRestart

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Gaussian Unified.Clock
variable {Ω : Type*}

theorem drift_shift (τ : Ω → ℝ≥0) (X : Paths.Process Ω) (f : ℝ → ℝ) (ω : Ω) (t : ℝ≥0)
    (hi : IntegrableOn (drift X f ω) (Ioc (τ ω : ℝ) (↑(τ ω + t) : ℝ)) volume) :
    IntegrableOn (drift (fun s z => X (τ z+s) z) f ω) (Ioc (0:ℝ) t) volume ∧
    (∫ s in Ioc (0:ℝ) t, drift (fun s z => X (τ z+s) z) f ω s) =
      ∫ s in Ioc (τ ω : ℝ) (↑(τ ω + t) : ℝ), drift X f ω s := by
  let b := fun x : ℝ => (τ ω:ℝ) + x
  let A := Ioc (τ ω : ℝ) (↑(τ ω + t) : ℝ)
  have hb : MeasurePreserving b volume volume := measurePreserving_add_left _ _
  have he : MeasurableEmbedding b := (Homeomorph.addLeft (τ ω:ℝ)).measurableEmbedding
  have ha : b ⁻¹' A = Ioc (0:ℝ) t := by
    ext x
    simp [b,A]
  have hx : EqOn (drift X f ω ∘ b) (drift (fun s z => X (τ z+s) z) f ω) (Ioc (0:ℝ) t) := by
    intro x hx
    simp [Function.comp_apply,drift,b,Real.toNNReal_add (τ ω).coe_nonneg hx.1.le]
  have h := hb.setIntegral_preimage_emb he (drift X f ω) A
  have hj : IntegrableOn (drift X f ω ∘ b) (b ⁻¹' A) volume :=
    he.integrableOn_map_iff.mp (by rw [hb.map_eq]; exact hi)
  rw [ha] at h hj
  exact ⟨hj.congr_fun hx measurableSet_Ioc, (setIntegral_congr_fun measurableSet_Ioc hx).symm.trans h⟩
end Unified.Shift
