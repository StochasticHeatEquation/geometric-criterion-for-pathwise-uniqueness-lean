import Left11
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
open scoped ENNReal
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

-- Compensation may be supplied on each bounded space/mark band.
-- Its RHS vanishes by the left-density identification, with no moment bound on counts.
abbrev Marked (Ω : Type*) := Ω × ℝ × ℝ × ℝ
def exceptional (ν : Ω → ℝ → Measure ℝ) (a : Ω → ℝ → ℝ → ℝ)
    (p : Marked Ω) : ℝ≥0∞ := by
  classical
  exact if ν p.1 p.2.1 = 0 ∧ a p.1 p.2.1 p.2.2.1 ≠ 0 then 1 else 0

theorem zero_count (μ : Measure Ω) (ν : Ω → ℝ → Measure ℝ) (a : Ω → ℝ → ℝ → ℝ)
    (count : ℕ → Ω → ℝ≥0∞) (intensity : ℕ → Measure (Marked Ω))
    (comp : ∀ i, (∫⁻ o, count i o ∂μ) = ∫⁻ p, exceptional ν a p ∂intensity i)
    (density : ∀ i, ∀ᵐ p ∂intensity i, ν p.1 p.2.1 = 0 → a p.1 p.2.1 p.2.2.1 = 0) :
    ∀ i, (∫⁻ o, count i o ∂μ) = 0 := by
  intro i
  rw [comp i]
  have h : exceptional ν a =ᵐ[intensity i] 0 := by
    filter_upwards [density i] with p hp
    exact if_neg (fun he => he.2 (hp he.1))
  rw [lintegral_congr_ae h]
  simp

variable (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0)
local notation "A₈" => suiteOf s j w b₀ f hj
theorem path_drift_left (μ : Measure X) (D : PathData Ω) [IsSFiniteKernel D.m]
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
    (ν : Ω → ℝ → Measure ℝ) (a : ℝ) (ha0 : 0 < a) (ch ct cx : Coord μ) :
    let W := P.windowFor D sample t h x hp
    let ψ := fun u => P.psi A₈ (W.now u).z (W.now u).n
    let dhΨ := fun u => if (W.now u).z = 0 then 0 else deriv (P.Psi A₈ (ρ u) (x u)) (h u)
    let L := fun u => if (W.now u).z = 0 then 0 else P.Ls A₈ (ρ u) (x u) (h u)
    let xxH := fun u => if (W.now u).z = 0 then 0 else
      deriv (deriv (fun y => P.H (A₈).F (P.q1 (ρ u) y (h u)))) (x u)
    (∀ᵐ u ∂μ, t u < D.T ∧
      (∀ r ∈ Icc 0 D.T, IsFiniteMeasure (D.m (r,sample u))) ∧
      (∀ r ∈ Icc 0 D.T, W.Z u r = ∫ y, witnessHeat a y ∂D.m (r,sample u)) ∧
      (∀ r ∈ Ioc 0 D.T, ∃ l : ℝ, Tendsto (W.mass u) (𝓝[<] r) (𝓝 l)) ∧
      MonotoneOn (W.Aj u) (Icc 0 D.T) ∧ MonotoneOn (W.A₂ u) (Icc 0 D.T) ∧
      LeftSafe D.T (fun r => D.m (r,sample u)) (ν (sample u)) ∧
      (∀ r ∈ Icc 0 D.T, D.m (r,sample u) = 0 →
        ∀ v ∈ Icc r D.T, D.m (v,sample u) = 0) ∧
      (∀ r ∈ Ioc 0 D.T, IsFiniteMeasure (ν (sample u) r) ∧
        Tendsto (W.Z u) (𝓝[<] r) (𝓝 (∫ y, witnessHeat a y ∂ν (sample u) r))) ∧
      (∀ v ∈ Icc 0 D.T, ∃ l : ℝ, 0 ≤ l ∧ l ≤ (W.path u v).z ∧
        Tendsto (fun r => (W.path u r).z) (𝓝[<] v) (𝓝 l))) →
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
  intro W ψ dhΨ L xxH laws H T B
  refine P.path_drift_generator s j w b₀ f hj μ D sample t h x hp mo mt mh mx σ φ dh ds dxx ρ
    sign pos ha hb hc ma mb mc good a ha0 ch ct cx ?_ H T B
  filter_upwards [laws] with u hu
  obtain ⟨ht,finite,hz,lm,ja,sq,safe,absorb,past,left⟩ := hu
  refine ⟨ht,finite,hz,lm,ja,sq,?_,left⟩
  intro v hv hne
  obtain ⟨cur,old⟩ := live_prefix safe absorb hv hne
  refine ⟨cur,?_⟩
  intro r hr
  obtain ⟨fin,lim⟩ := past r ⟨hr.1,hr.2.trans hv.2⟩
  exact ⟨ν (sample u) r,fin,old r hr,lim⟩
#check path_drift_left
#print axioms zero_count
#print axioms path_drift_left
end Gen.Par
