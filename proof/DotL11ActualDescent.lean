import DotL11ActualGrid
import Dot03Bridge.Group13Adapter

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

variable {α γ : ℝ} {T : ℝ≥0} {Ω : Type u}

/-- Equality for every sample and pole. The included right endpoint uses
the very same measurable terminal value on both sides. -/
theorem original_bridge (X : Paths.Process Ω) (ht : 0 < T)
    (ω : Ω) (x : ℝ) (s : Icc 0 T) :
    bridgeValue T X (Dot03Bridge.finish X ht) ω x s =
      Dot03Bridge.bridge X ht x s.val ω := by
  rcases lt_or_eq_of_le s.property.2 with h|h
  · rw [bridgeValue,ite_eq_right h.ne,Dot03Bridge.bridge,ite_eq_left h]
    unfold Unified.Local18.Backward.Pinned.back
    rw [NNReal.coe_sub h.le]
  · rw [bridgeValue,ite_eq_left h,Dot03Bridge.bridge,ite_eq_right (not_lt.mpr h.ge)]

theorem original_drop (X : Paths.Process Ω) (ht : 0 < T) (x w : ℝ) :
    {ω | iInf (bridgeValue T X (Dot03Bridge.finish X ht) ω x) ≤ w / 2} =
      Dot03Bridge.dropEvent X ht x ((1/2)*w) := by
  ext ω
  have hi : bridgeValue T X (Dot03Bridge.finish X ht) ω x =
      fun s : Icc 0 T => Dot03Bridge.bridge X ht x s.val ω :=
    funext (original_bridge X ht ω x)
  simp only [Dot03Bridge.dropEvent,mem_ofPred_eq,hi,show (1/2:ℝ)*w = w/2 by ring]

/-- Constants precede the regularization, time, filtered probability space,
driver, finite initial measure, path and spatial pole. -/
theorem actual_descent_all (ok : RootAux.Admissible α γ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 0 < T → BridgeDescent.{u} r γ T c C := by
  obtain ⟨c,C,hc,hC,h⟩ := Dot03Bridge.bridge_descent_original.{u}
    ok.lower ok.upper ok.power ok.sub (show (1/2:ℝ) ∈ Ioo 0 1 from by constructor <;> norm_num)
  refine ⟨c,C,hc,hC,?_⟩
  intro r T hT Ω m Q ip F iF jF D μ X a sol
  obtain ⟨_,_,_,hm,he,hd⟩ := h (d:=D) (b:=r.scheme) sol T hT
  refine ⟨Dot03Bridge.finish X hT,hm,?_,?_⟩
  · filter_upwards [he] with ω hw
    exact ⟨Eventually.of_forall (Dot03Bridge.finish_nonneg X hT ω),hw⟩
  · intro x
    rw [original_drop,← neg_mul]
    exact (hd x).2.2

theorem actual_descent (ok : RootAux.Admissible α γ) : Descent.{u} α γ := by
  obtain ⟨c,C,hc,hC,h⟩ := actual_descent_all.{u} ok
  exact ⟨c,C,hc,hC,fun b T hT _ => h (ofFixed b) T (zero_lt_one.trans_le hT)⟩

theorem actual_upper_input (ok : RootAux.Admissible α γ) : UpperInput.{u} α γ :=
  upper_input (actual_descent ok)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
