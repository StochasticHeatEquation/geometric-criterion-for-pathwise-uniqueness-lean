import Unified.Local16.ZoomControl
import Unified.Local16.StartSpatial

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal
noncomputable section
namespace Unified.Local16.Control

variable {L M : ℝ} {μ : FiniteMeasure ℝ}

open ProbabilityTheory Unified.Stable
universe v
variable {γ : ℝ}

def zoomJump (a : Index) (γ : ℝ) {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) : Prop :=
  ∃ F : Filtration ℝ≥0 m, F.IsComplete P ∧ F.IsRightContinuous ∧
    ∃ (D : MarkedPRM a P F) (u : Paths.Field Ω), Shift.JumpStart D γ (fun _ => μ) X u

theorem jump_one_test (a : Index) (hγ : 1/a.val ≤ γ ∧ γ < 1) (hL : 0 < L) :
    OneTestControl (zoomJump.{v} a γ) L 8 := by
  intro A f K η hA hf hk hη
  obtain ⟨b,hb,henv⟩ := zoom_envelope hf
  obtain ⟨H,hH,h₁,h₂⟩ := zoom_derivatives hA
  obtain ⟨δ₀,h₀,hs⟩ := start_spatial.{v} a hγ (Or.inr rfl)
    (show IsCompact (tsupport A) from hA.2) K b H L hb hH 1 hη
  refine ⟨δ₀,h₀,fun δ hδ => ?_⟩
  obtain ⟨ht,N,l,_,_,hp,hu⟩ := hs δ hδ
  refine ⟨ht,_,hp,?_⟩
  intro Ω m P hP μ X hm sol
  obtain ⟨F,hF,hr,D,u,h⟩ := sol
  have he := hu (D := D) A (fun _ => f) hA.1 subset_closure hk h₁ h₂
    (fun _ => hf.1) (fun _ => henv) hm h
  have hsA : supA A ≤ K :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hk x)
  refine he.trans (measureReal_mono ?_)
  rintro w ⟨hw,hb'⟩
  rw [show (128:ℝ)/2 = 64 by norm_num] at hb'
  exact ⟨hw 0,hb'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsA) (by positivity))⟩

/-- First amplification in unscaled coordinates of v8 zoom-access-proof, lines 11–19.
Both inequalities concern the very same terminal state. -/
theorem first_amplification (a : Index) (hγ : 1/a.val ≤ γ ∧ γ < 1) (hL : 0 < L)
    (hne : (zoomBox L).Nonempty) :
    ∃ R : ℕ, 0 < sInf ((fun μ => pair μ (seed R)) '' zoomBox L) ∧
    ∀ M : ℝ, 1 ≤ M → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
    ∃ p : ℝ, 0 < p ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
      {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
      {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω},
      μ ∈ zoomBox L → Unified.Stable.Solution D γ μ X u →
      p ≤ P.real {w | 1/(4*L) * M ≤ pair (X δ.toNNReal w) (seed R) ∧
        pair (X δ.toNNReal w) (heatKernel 64) ≤ 8 * (1+L) * M} := by
  obtain ⟨R,hi,hs⟩ := amplification_of_short hL hne (jump_one_test.{v} a hγ hL)
  refine ⟨R,hi,fun M hM => ?_⟩
  obtain ⟨δ₀,h₀,hu⟩ := hs M hM
  refine ⟨δ₀,h₀,fun δ hδ => ?_⟩
  obtain ⟨ht,p,hp,h⟩ := hu δ hδ
  refine ⟨ht,p,hp,?_⟩
  intro Ω m F P hP hF hr D μ X u hm sol
  exact h (X := X) hm ⟨F,hF,hr,D,u,(Shift.jump_start_iff.mp sol.toLocal).2⟩

end Unified.Local16.Control
