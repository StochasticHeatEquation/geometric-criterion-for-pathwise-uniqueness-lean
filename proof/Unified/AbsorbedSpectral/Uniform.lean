import Unified.AbsorbedSpectral.Ready

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
open Unified.Local19
open SHEUnified.K3
open Theory12.HAP (localCompact mass128)
universe v
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic

variable {i : Option Stable.Index} {γ : ℝ} {r δ : ℝ≥0} {f : AbsorptionSign.Test}
  (sf : HasCompactSupport (⇑f)) (hf : ∀ x, 0 ≤ f x)

def Ready.terminal (p : Ready.{v} i γ r) (δ : ℝ≥0) (j : Fin 2) (w : p.w.Ω) : FM :=
  focus (1-(δ:ℝ)) (powerIndex (orderedAlpha i) γ) 0 (pairVec p.w.X p.w.U j (r+δ) w)

theorem focus_eq_zoom (ν : FM) (s k : ℝ) :
    focus s k 0 ν = CriticalGeometry.zoomState ν s k 0 := rfl

theorem moment_eq_zoomY (ν : FM) (δ k : ℝ) :
    moment (focus (1-δ) k 0 ν) 128 = SHEUnified.K3.Physical.zoomY δ k ν := rfl

def Ready.testEvent (p : Ready.{v} i γ r) (δ : ℝ≥0) (ψ : ℝ → ℝ) (ε : ℝ) (j : Fin 2) : Set p.w.Ω :=
  {w | ε ≤ |(∫ y, ψ y ∂(p.terminal δ j w : Measure ℝ)) -
    ∫ y, ψ y * Theory06.Vague.transform γ f (p.g j w) y|}

def Ready.tailEvent (p : Ready.{v} i γ r) (δ : ℝ≥0) (M : ℝ) (j : Fin 2) : Set p.w.Ω :=
  {w | M < moment (p.terminal δ j w) 128}

theorem uniform_test_actual (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    {A : Set (ℝ → ℝ)} {M ε τ : ℝ} (ha : ∀ g ∈ A, Integrable g ∧ 0 ≤ᵐ[volume] g ∧ mass128 g ≤ M)
    (hc : localCompact A) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsψ : HasCompactSupport ψ)
    (he : 0 < ε) (ht : 0 < τ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ δ : ℝ≥0, (δ:ℝ)=d → ∀ hd : 0 < δ,
      ∀ p : Ready.{v} i γ r, ∀ E : Set p.w.Ω, MeasurableSet[p.w.F r] E →
        p.w.P E ≠ 0 → (∀ j, ∀ᵐ a ∂p.w.P, a ∈ E → p.g j a ∈ A) →
      ∀ j, ((p.law sf hf δ hd)[|E]).real (p.testEvent (f:=f) δ ψ ε j) < τ := by
  cases i with
  | none =>
    obtain ⟨_,_,h⟩ := Fixed.uniform_weak_white (f:=f) (by simpa only [orderedAlpha] using hg.1) hg.2 hf sf ha hc hψ hsψ he ht
    filter_upwards [h] with d hd'
    intro δ hδ hd p E mE pE mem j
    have h0 := (hd' δ hδ hd p.w.P p.w.F (PairDriver.selected p.w) r p.g
      (pairVec p.w.μ p.w.ν) (pairVec p.w.X p.w.U) (pairVec p.w.u p.w.v)
      (PairDriver.white_spec p.w) p.mg p.ag E mE pE mem j).1
    apply lt_of_le_of_lt (measureReal_mono ?_) h0
    intro a ha'
    exact Or.inr (by simpa only [Ready.testEvent,mem_setOf_eq,Ready.terminal,focus_eq_zoom,
      hδ,Fixed.exponent,powerIndex,orderedAlpha] using ha')
  | some a =>
    obtain ⟨_,_,h⟩ := Fixed.uniform_weak_jump (a:=a) (f:=f) hg.1 hg.2 hf sf ha hc hψ hsψ he ht
    filter_upwards [h] with d hd'
    intro δ hδ hd p E mE pE mem j
    have h0 := (hd' δ hδ hd p.w.P p.w.F (PairDriver.selected p.w) r p.g
      (pairVec p.w.μ p.w.ν) (pairVec p.w.X p.w.U) (pairVec p.w.u p.w.v)
      (PairDriver.jump_spec p.w) p.mg p.ag E mE pE mem j).1
    apply lt_of_le_of_lt (measureReal_mono ?_) h0
    intro a ha'
    exact Or.inr (by simpa only [Ready.testEvent,mem_setOf_eq,Ready.terminal,focus_eq_zoom,
      hδ,Fixed.exponent,powerIndex,orderedAlpha] using ha')

theorem uniform_tail_actual (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    {A : Set (ℝ → ℝ)} {M τ : ℝ} (ha : ∀ g ∈ A, Integrable g ∧ 0 ≤ᵐ[volume] g ∧ mass128 g ≤ M)
    (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ δ : ℝ≥0, ∀ hd : 0 < δ, (δ:ℝ) ≤ 1/2 →
      ∀ p : Ready.{v} i γ r, ∀ E : Set p.w.Ω, MeasurableSet[p.w.F r] E →
        p.w.P E ≠ 0 → (∀ j, ∀ᵐ a ∂p.w.P, a ∈ E → p.g j a ∈ A) →
      ∀ j, ((p.law sf hf δ hd)[|E]).real (p.tailEvent δ R j) < τ := by
  cases i with
  | none =>
    obtain ⟨R,hR,h⟩ := Fixed.uniform_tail_white (f:=f) (by simpa only [orderedAlpha] using hg.1) hg.2 hf sf ha ht
    refine ⟨R,hR,?_⟩
    intro δ hd hδ p E mE pE mem j
    have h0 := h δ hd hδ p.w.P p.w.F (PairDriver.selected p.w) r p.g
      (pairVec p.w.μ p.w.ν) (pairVec p.w.X p.w.U) (pairVec p.w.u p.w.v)
      (PairDriver.white_spec p.w) p.mg p.ag E mE pE mem j
    simpa only [Ready.law,Ready.likelihood,Theory05.Walsh.law,Ready.tailEvent,Ready.terminal,moment_eq_zoomY,Fixed.exponent,powerIndex,
      orderedAlpha] using h0
  | some a =>
    obtain ⟨R,hR,h⟩ := Fixed.uniform_tail_jump (a:=a) (f:=f) hg.1 hg.2 hf sf ha ht
    refine ⟨R,hR,?_⟩
    intro δ hd hδ p E mE pE mem j
    have h0 := h δ hd hδ p.w.P p.w.F (PairDriver.selected p.w) r p.g
      (pairVec p.w.μ p.w.ν) (pairVec p.w.X p.w.U) (pairVec p.w.u p.w.v)
      (PairDriver.jump_spec p.w) p.mg p.ag E mE pE mem j
    simpa only [Ready.law,Ready.likelihood,Theory05.Walsh.law,Ready.tailEvent,Ready.terminal,moment_eq_zoomY,Fixed.exponent,powerIndex,
      orderedAlpha] using h0

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.uniform_test_actual
#print axioms Unified.AbsorbedSpectral.uniform_tail_actual
