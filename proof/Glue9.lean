import Slices9
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
structure Coord (μ : Measure X) where
  Y : Type
  Z : Type
  [y : MeasurableSpace Y]
  [z : MeasurableSpace Z]
  ν : Measure Y
  ξ : Measure Z
  [sy : SFinite ν]
  [sz : SFinite ξ]
  e : Y × Z → X
  mp : MeasurePreserving e (ν.prod ξ) μ
attribute [instance] Coord.y Coord.z Coord.sy Coord.sz

structure Along {μ : Measure X} (C : Coord μ) (u v : X → ℝ) : Prop where
  a : Integrable u μ
  b : Integrable v μ
  sections : ∀ᵐ y ∂C.ν, (∫ t, u (C.e (y,t)) ∂C.ξ) = ∫ t, v (C.e (y,t)) ∂C.ξ

theorem Along.eq {μ : Measure X} {C : Coord μ} {u v : X → ℝ} (s : Along C u v) :
    (∫ x, u x ∂μ) = ∫ x, v x ∂μ := section_transfer C.mp s.a s.b s.sections

variable (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0)
local notation "A₈" => suiteOf s j w b₀ f hj
theorem path_drift (μ : Measure X) (D : PathData Ω) [IsSFiniteKernel D.m]
    (sample : X → Ω) (t h x : X → ℝ) (hp : ∀ u, 0 < h u)
    (mo : Measurable sample) (mt : Measurable t) (mh : Measurable h) (mx : Measurable x)
    (σ : ℝ) (φ dh ds dxx : X → ℝ) (ρ : X → ℝ → ℝ)
    (sign : P.ShapeSign A₈ σ) (pos : ∀ u, 0 ≤ φ u)
    (ha : Integrable (fun u => φ u+h u*dh u+σ*φ u) μ)
    (hb : Integrable (fun u => -h u*ds u) μ)
    (hc : Integrable (fun u => -h u/2*dxx u) μ)
    (ma : Measurable (fun u => φ u+h u*dh u+σ*φ u))
    (mb : Measurable (fun u => -h u*ds u))
    (mc : Measurable (fun u => -h u/2*dxx u))
    (good : ∀ᵐ u ∂μ, D.m (t u,sample u) = ac (ρ u) ∧ Measurable (ρ u) ∧
      (∀ y, 0 ≤ ρ u y) ∧ Integrable (ρ u) ∧ Integrable (fun y => ρ u y ^ 2))
    (ch ct cx : Coord μ) (dhΨ L xxH : X → ℝ) :
    let W := P.windowFor D sample t h x hp
    let ψ := fun u => P.psi A₈ (W.now u).z (W.now u).n
    (∀ᵐ u ∂μ, t u < D.T ∧
      (∃ K, ∀ r ∈ Icc 0 D.T, max (W.mass u r) (max (W.Aj u r) (W.A₂ u r)) ≤ K) ∧
      (∀ v ∈ Icc 0 D.T, 0 < (W.path u v).z → ∃ z > 0, ∀ r ∈ Icc 0 v, z ≤ W.Z u r) ∧
      (∀ v ∈ Icc 0 D.T, ∃ l : ℝ, 0 ≤ l ∧ l ≤ (W.path u v).z ∧
        Tendsto (fun r => (W.path u r).z) (𝓝[<] v) (𝓝 l))) →
    (∀ᵐ u ∂μ, -h u*dhΨ u+σ*ψ u+h u*L u-h u/2*xxH u =
      if (W.now u).z = 0 then 0 else P.pointDrift A₈ σ (ρ u) (x u) (h u)) →
    (∀ i, Along ch
      (fun u => (W.active i).indicator (fun y => φ y+h y*dh y+σ*φ y) u * ψ u)
      (fun u => (W.active i).indicator φ u * (-h u*dhΨ u+σ*ψ u))) →
    (∀ i, Along ct
      (fun u => -h u*ds u * P.test A₈ (W.stopped i u).z (W.stopped i u).n)
      (fun u => (W.active i).indicator φ u * (h u*L u))) →
    (∀ i, Along cx
      (fun u => (W.active i).indicator (fun y => -h y/2*dxx y) u * P.H (A₈).F (W.now u).z)
      (fun u => (W.active i).indicator φ u * (-h u/2*xxH u))) →
    (∫ u, P.adjoint A₈ σ (h u) (φ u) (dh u) (ds u) (dxx u) (W.now u) ∂μ) ≤ 0 := by
  intro W ψ bounds ident H T B
  obtain ⟨rn,rs⟩ := P.path_readable D sample t h x hp mo mt mh mx
  refine P.window_drift s j w b₀ f hj μ W σ φ dh ds dxx ρ sign pos ha hb hc ma mb mc mt
    (fun i => (rs i).1) rn (fun i => (rs i).2) ?_ ?_ ?_
  · filter_upwards [bounds] with u hu
    exact W.ending_of_bounds u hu.1 hu.2.1 hu.2.2.1 (D.rz (sample u)) hu.2.2.2
  · filter_upwards [good] with u hu
    exact ⟨hp u,P.path_good D sample t h x hp u (ρ u) hu.1,hu.2⟩
  intro i
  refine (combine_three μ (W.active i) φ h (fun _ => σ)
    (fun y => φ y+h y*dh y+σ*φ y) (fun y => -h y*ds y) (fun y => -h y/2*dxx y) ψ
    (fun u => P.test A₈ (W.stopped i u).z (W.stopped i u).n)
    (fun u => P.H (A₈).F (W.now u).z) dhΨ L xxH
    (H i).a (T i).a (B i).a (H i).b (T i).b (B i).b (H i).eq (T i).eq (B i).eq).trans ?_
  exact integral_congr_ae (ident.mono (fun u hu => congrArg ((W.active i).indicator φ u * ·) hu))
#print axioms path_drift
end Gen.Par
