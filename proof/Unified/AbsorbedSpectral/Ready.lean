import Unified.AbsorbedSpectral.Tight
import K3UniformTail

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
open Unified.Local19
open SHEUnified.K3
open Theory06.Vague (density)
universe v

attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic
variable {i : Option Stable.Index} {γ : ℝ} {r δ : ℝ≥0}

def pairVec {E : Type*} (x y : E) : Fin 2 → E := fun j => if j=0 then x else y
@[simp] theorem pairVec_zero {E : Type*} (x y : E) : pairVec x y 0 = x := by simp [pairVec]
@[simp] theorem pairVec_one {E : Type*} (x y : E) : pairVec x y 1 = y := by simp [pairVec]

def PairDriver (w : RawPair.{v} i γ) : Type v :=
  match i with
  | none => WhiteNoise w.P w.F
  | some a => Stable.MarkedPRM a w.P w.F

def PairDriver.selected (w : RawPair.{v} i γ) : PairDriver w := by
  cases i with
  | none => exact w.common.choose
  | some a => exact w.common.choose

theorem PairDriver.white_spec (w : RawPair.{v} none γ) :
    ∀ j, Gaussian.WeakSolution (PairDriver.selected w) γ (pairVec w.μ w.ν j)
      (pairVec w.X w.U j) (pairVec w.u w.v j) := by
  have h := w.common.choose_spec
  intro j
  fin_cases j
  · exact h.1
  · exact h.2

theorem PairDriver.jump_spec {a : Stable.Index} (w : RawPair.{v} (some a) γ) :
    ∀ j, Stable.LocalWeakSolution (PairDriver.selected w) γ (pairVec w.μ w.ν j)
      (pairVec w.X w.U j) (pairVec w.u w.v j) := by
  have h := w.common.choose_spec
  intro j
  fin_cases j
  · exact h.1
  · exact h.2

structure Ready (i : Option Stable.Index) (γ : ℝ) (r : ℝ≥0) where
  w : RawPair.{v} i γ
  g : Fin 2 → w.Ω → ℝ → ℝ
  mg : ∀ j, Measurable[(w.F r).prod (borel ℝ)] (Function.uncurry (g j))
  ag : ∀ j, ∀ᵐ a ∂w.P, Integrable (g j a) ∧ 0 ≤ᵐ[volume] g j a ∧
      (pairVec w.X w.U j r a : Measure ℝ) = density (g j a)

def Ready.prepare (w : RawPair.{v} i γ) (hr : 0 < r) : Ready.{v} i γ r := by
  let e := raw_cut_density w hr
  let g := e.choose
  let h := e.choose_spec.choose
  have spec := e.choose_spec.choose_spec
  have mg := spec.1
  have mh := spec.2.1
  have hg := spec.2.2.1
  have hh := spec.2.2.2
  refine ⟨w,pairVec g h,?_,?_⟩
  · intro j; fin_cases j
    · exact mg
    · exact mh
  · intro j; fin_cases j
    · simpa only [pairVec_zero] using hg.mono fun _ h => ⟨h.2.1,h.2.2,h.1⟩
    · simpa only [pairVec_one] using hh.mono fun _ h => ⟨h.2.1,h.2.2,h.1⟩

variable {f : AbsorptionSign.Test} (sf : HasCompactSupport (⇑f)) (hf : ∀ x, 0 ≤ f x)

def Ready.likelihood (p : Ready.{v} i γ r) (δ : ℝ≥0) (hd : 0 < δ) : p.w.Ω → ℝ := by
  cases i with
  | none => exact SHEUnified.K3.Zoom.squareW (PairDriver.selected p.w) sf r δ
  | some a =>
    exact Cut.L (Cut.shiftedD (PairDriver.selected p.w) r) (Cut.remove a 0 δ hd f.continuous sf hf)

def likelihoodCap (i : Option Stable.Index) (δ : ℝ≥0) (hd : 0 < δ) : ℝ :=
  match i with
  | none => Real.exp (Theory05.Walsh.budget (-⇑f) 1 1 δ)
  | some a => Real.exp ((Stable.intensity a).real (Cut.remove a 0 δ hd f.continuous sf hf).carrier)

theorem Ready.likelihood_spec (p : Ready.{v} i γ r) (δ : ℝ≥0) (hd : 0 < δ) :
    Fixed.Likelihood p.w.P p.w.F r δ (p.likelihood sf hf δ hd) (likelihoodCap sf hf i δ hd) := by
  cases i with
  | none => exact Fixed.square_moments (PairDriver.selected p.w) sf r δ
  | some a => exact Fixed.jump_moments (PairDriver.selected p.w) sf hf r δ hd

def Ready.law (p : Ready.{v} i γ r) (δ : ℝ≥0) (hd : 0 < δ) : Measure p.w.Ω :=
  p.w.P.withDensity (fun a => ENNReal.ofReal (p.likelihood sf hf δ hd a))

theorem Ready.meanTest (p : Ready.{v} i γ r) (δ : ℝ≥0) (hd : 0 < δ)
    {E : Set p.w.Ω} (hE : MeasurableSet[p.w.F r] E) :
    (∫ a in E, p.likelihood sf hf δ hd a ∂p.w.P) = p.w.P.real E := by
  obtain ⟨_,_,hi,_,hm,_⟩ := p.likelihood_spec sf hf δ hd
  rw [← setIntegral_condExp (p.w.F.le r) hi hE]
  rw [integral_congr_ae (ae_restrict_of_ae hm),setIntegral_const,smul_eq_mul,mul_one]

theorem Ready.past (p : Ready.{v} i γ r) (δ : ℝ≥0) (hd : 0 < δ)
    {E : Set p.w.Ω} (hE : MeasurableSet[p.w.F r] E) :
    p.law sf hf δ hd E = p.w.P E := by
  obtain ⟨pos,ml,hi,_,_,_⟩ := p.likelihood_spec sf hf δ hd
  exact likelihood_past_eq (ml.mono (p.w.F.le _) le_rfl) pos hi
    (fun _ hE => p.meanTest sf hf δ hd hE) hE

instance Ready.probability (p : Ready.{v} i γ r) (δ : ℝ≥0) (hd : 0 < δ) :
    IsProbabilityMeasure (p.law sf hf δ hd) :=
  ⟨(p.past sf hf δ hd MeasurableSet.univ).trans measure_univ⟩

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.Ready.likelihood_spec
#print axioms Unified.AbsorbedSpectral.Ready.past
