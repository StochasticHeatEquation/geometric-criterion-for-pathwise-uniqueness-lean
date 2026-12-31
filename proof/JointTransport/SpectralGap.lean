import JointTransport.RigidOriginal
import Unified.Local17.ActualSpectral

/- Optional producer for the spectral portion of the argument.
Use only the strict-radius branch. No vague regularity is inferred
from Holder regularity or from the existence of a normalized witness. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY)

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

theorem gap_from_actual_spectral
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    {b C : ℝ} (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (w : OrderedWeakFamily.{v} i γ) (occ : originalSurvival w)
    (tail : tail26 (orderedKernel.{v} i hg) b C)
    (vague : testSmoothing (transition (orderedKernel.{v} i hg)
      (powerIndex (orderedAlpha i) γ) b) (1/8))
    (access : zoomAccess (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b)
    {B M : ℝ} (hB : 0 < B) (hd : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ j, A n j)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n j, p.real (A n j) ≤ B * readQ (orderedKernel.{v} i hg)
      focus (powerIndex (orderedAlpha i) γ) (b^n) wide (x n j))
    (weights : ∀ n j, wide (x n j) ≤ M)
    (strict : b^(1/2:ℝ) < radius (transition (orderedKernel.{v} i hg)
      (powerIndex (orderedAlpha i) γ) b)) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    ∃ Φ : FM → ℝ, Spectral K k ρ Φ ∧ Φ 0 = 0 ∧
      (⨆ μ : Local17.Physical.State, Φ μ.val / wide μ.val) = 1 ∧
      ∀ L : ℝ, 0 < L → ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : Pair.{v} i γ L, 0 ≤ D Φ k ρ t z := by
  let K := orderedKernel.{v} i hg
  let k := powerIndex (orderedAlpha i) γ
  let r := radius (transition K k b)
  let ρ := Real.log r / Real.log b
  have h1 : b < 1 := by linarith [hb.2]
  have actual := ordered_actual.{v} hg
  have surv := ordered_local_survival hg w occ ⟨hb.1,h1⟩
  obtain ⟨_,_,hr,eq,_,Φ,hm,_,h0,hw,_,hu,hbox,eigen⟩ :=
    actual_spectral actual tail (actual_scaling actual) hb surv vague access
      hB hd ph cover num events weights
  have hu' : ρ < 1/2 := by
    apply lt_of_le_of_ne hr.2
    intro bad
    have eq' : b ^ ρ = r := eq
    change ρ = (1/2:ℝ) at bad
    rw [bad] at eq'
    exact strict.ne eq'
  have e : Spectral K k ρ Φ := spectral_of_actual_witness ⟨hr.1,hu'⟩ hm hw hbox eigen
  exact ⟨Φ,e,h0,hu,fun _ hl _ ht z => D_nonneg hg e hl ht z⟩

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.gap_from_actual_spectral
#print axioms Unified.JointTransport.Rigidity.gap_from_actual_spectral
