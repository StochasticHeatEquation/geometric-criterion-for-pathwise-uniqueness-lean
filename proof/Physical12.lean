import L112
import Path11
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
namespace Physical
variable {Ω : Type} [MeasurableSpace Ω]
variable (D : PathData Ω) {a : ℝ} (ha : 0 < a) (A : Suite)
    (ρ : ℝ × Ω → ℝ → ℝ)
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (R b : ℝ)
local notation "vol₁₂" => boxVol μ D.T R a b

theorem pull_good {Q : ℝ × Ω → Prop} (h : ∀ᵐ z ∂ST μ D.T, Q z) :
    ∀ᵐ p ∂boxVol μ D.T R a b, Q p.1 := Measure.quasiMeasurePreserving_fst.ae h

theorem pull_path {Q : Ω → Prop} (h : ∀ᵐ o ∂μ, Q o) :
    ∀ᵐ p ∂boxVol μ D.T R a b, p.1.1 < D.T ∧ Q p.1.2 := by
  have hT : ∀ᵐ t ∂clockVol D.T, t < D.T := by
    unfold clockVol
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ e => e.2)
  have h1 : ∀ᵐ z ∂ST μ D.T, z.1 < D.T := Measure.quasiMeasurePreserving_fst.ae hT
  have h2 : ∀ᵐ z ∂ST μ D.T, Q z.2 := Measure.quasiMeasurePreserving_snd.ae h
  exact Measure.quasiMeasurePreserving_fst.ae (h1.and h2)

def pathLaw (ν : Ω → ℝ → Measure ℝ) (o : Ω) :=
    (∀ r ∈ Icc 0 D.T, IsFiniteMeasure (D.m (r,o))) ∧
    (∀ r ∈ Icc 0 D.T, D.Z o r = ∫ y, witnessHeat a y ∂D.m (r,o)) ∧
    (∀ r ∈ Ioc 0 D.T, ∃ l : ℝ, Tendsto (D.mass o) (𝓝[<] r) (𝓝 l)) ∧
    MonotoneOn (D.Aj o) (Icc 0 D.T) ∧ MonotoneOn (D.A₂ o) (Icc 0 D.T) ∧
    LeftSafe D.T (fun r => D.m (r,o)) (ν o) ∧
    (∀ r ∈ Icc 0 D.T, D.m (r,o) = 0 → ∀ v ∈ Icc r D.T, D.m (v,o) = 0) ∧
    (∀ r ∈ Ioc 0 D.T, IsFiniteMeasure (ν o r) ∧
      Tendsto (D.Z o) (𝓝[<] r) (𝓝 (∫ y, witnessHeat a y ∂ν o r))) ∧
    (∀ h : ℝ, ∀ hh : 0 < h, ∀ x : ℝ, ∀ v ∈ Icc 0 D.T, ∃ l : ℝ,
      0 ≤ l ∧ l ≤ (P.stateAt (D.m (v,o)) h x hh).z ∧
      Tendsto (fun r => (P.stateAt (D.m (r,o)) h x hh).z) (𝓝[<] v) (𝓝 l))

variable (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0)
local notation "AA" => suiteOf s j w b₀ f hj
theorem drift [IsSFiniteKernel D.m] (hab : a ≤ b) (hR : 0 ≤ R)
    (ν : Ω → ℝ → Measure ℝ) (σ : ℝ) (φ dh ds dx dxx : Test) (dH : Point Ω → ℝ)
    (sign : P.ShapeSign AA σ) (pos : ∀ t x h, 0 ≤ φ t x h)
    (ia : Integrable (ca a σ φ dh) vol₁₂) (ib : Integrable (cb a ds) vol₁₂)
    (ic : Integrable (cc a dxx) vol₁₂)
    (ma : Measurable (ca a σ φ dh : Point Ω → ℝ))
    (mb : Measurable (cb a ds : Point Ω → ℝ))
    (mc : Measurable (cc a dxx : Point Ω → ℝ))
    (good : ∀ᵐ z ∂ST μ D.T, D.m z = ac (ρ z) ∧ Measurable (ρ z) ∧
      (∀ y, 0 ≤ ρ z y) ∧ Integrable (ρ z) ∧ Integrable (fun y => ρ z y ^ 2))
    (laws : ∀ᵐ o ∂μ, pathLaw P D (a := a) ν o)
    (K : ℝ) (hk : 0 ≤ K) (hf : ∀ᵐ p ∂vol₁₂, |lift φ p| ≤ K)
    (est : ∀ i : ℕ, ∃ B : ℝ × Ω → ℝ, Integrable B (ST μ D.T) ∧
    (∀ᵐ p ∂vol₁₂, p ∈ (win P D ha).active i →
      |-atH a p * hPsi P D ha AA ρ p + σ * valPsi P D ha AA p| ≤ B p.1 ∧
      |atH a p * generator P D ha AA ρ p| ≤ B p.1 ∧
      |-atH a p/2 * xxH P D ha AA ρ p| ≤ B p.1) ∧
    (AEStronglyMeasurable (hv P D ha AA ρ i σ φ) vol₁₂) ∧
    (AEStronglyMeasurable (tv P D ha AA ρ i φ) vol₁₂) ∧
    (AEStronglyMeasurable (xv P D ha AA ρ i φ) vol₁₂))
    (hslice : ∀ᵐ y ∂(ST μ D.T).prod (space R),
      let f := φ y.1.1 y.2
      let df := dh y.1.1 y.2
      let g := fun r => valPsi P D ha AA (y.1,y.2,r)
      let dg := fun r => hPsi P D ha AA ρ (y.1,y.2,r)
      (∀ r ∈ Icc a b, HasDerivAt f (df r) r) ∧
      (∀ r ∈ Icc a b, HasDerivAt g (dg r) r) ∧
      IntervalIntegrable df volume a b ∧ IntervalIntegrable dg volume a b ∧
      f a = 0 ∧ f b = 0)
    (xslice : ∀ᵐ y ∂(ST μ D.T).prod (cut a b),
      let f := fun x => φ y.1.1 x y.2
      let df := fun x => dx y.1.1 x y.2
      let ddf := fun x => dxx y.1.1 x y.2
      let g := fun x => valH P D ha AA (y.1,x,y.2)
      let dg := fun x => dH (y.1,x,y.2)
      let ddg := fun x => xxH P D ha AA ρ (y.1,x,y.2)
      (∀ x ∈ Icc (-R) R, HasDerivAt f (df x) x) ∧
      (∀ x ∈ Icc (-R) R, HasDerivAt df (ddf x) x) ∧
      (∀ x ∈ Icc (-R) R, HasDerivAt g (dg x) x) ∧
      (∀ x ∈ Icc (-R) R, HasDerivAt dg (ddg x) x) ∧
      IntervalIntegrable ddf volume (-R) R ∧ IntervalIntegrable ddg volume (-R) R ∧
      f (-R) = 0 ∧ f R = 0 ∧ df (-R) = 0 ∧ df R = 0)
    (tslice : ∀ i : ℕ, ∀ᵐ y ∂(space R).prod (cut a b),
      let f := fun t => φ t y.1 y.2
      let df := fun t => ds t y.1 y.2
      let F := rawTest P D ha AA y.1 y.2
      let G := fun t o => generator P D ha AA ρ ((t,o),y)
      (∀ t ∈ Icc 0 D.T, HasDerivAt f (df t) t) ∧ f 0 = 0 ∧ f D.T = 0 ∧
      Integrable df (clockVol D.T) ∧
      Integrable (Function.uncurry (gate (stop D i) G)) (ST μ D.T) ∧
      ∀ t ∈ Ioc 0 D.T, (∫ o, F (min t (stop D i o)) o ∂μ) - (∫ o, F 0 o ∂μ) =
        ∫ o, (∫ s in Ioc 0 (min t (stop D i o)), G s o) ∂μ)
    : (∫ p, P.adjoint AA σ (atH a p) (lift φ p) (lift dh p) (lift ds p) (lift dxx p)
      ((win P D ha).now p) ∂vol₁₂) ≤ 0 := by
  have mh : Measurable (atH a : Point Ω → ℝ) :=
    (posH_meas a).comp (measurable_snd.comp measurable_snd)
  have left := fun i => left_integrable P D ha AA μ R b i σ φ dh ds dxx ia ib ic
  have right (i : ℕ) : Integrable (hv P D ha AA ρ i σ φ) vol₁₂ ∧
      Integrable (tv P D ha AA ρ i φ) vol₁₂ ∧ Integrable (xv P D ha AA ρ i φ) vol₁₂ := by
    obtain ⟨B,hB,bd,u,v,z⟩ := est i
    exact right_integrable P D ha AA ρ μ R b i σ φ K hk hf B hB bd u v z
  refine P.path_drift_left s j w b₀ f hj vol₁₂ D (fun p => p.1.2) (fun p => p.1.1)
    (atH a) (fun p => p.2.1) (fun _ => posH_pos ha _) (by fun_prop) (by fun_prop)
    mh (by fun_prop) σ (lift φ) (lift dh) (lift ds) (lift dxx) (fun p => ρ p.1)
    sign (fun _ => pos _ _ _) ia ib ic ma mb mc (Measure.quasiMeasurePreserving_fst.ae good)
    ν a ha (ch μ D.T R a b) (ct μ D.T R a b) (cx μ D.T R a b) ?_ ?_ ?_ ?_
  · filter_upwards [pull_path D (a := a) μ R b laws] with p hp
    obtain ⟨t0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hp
    exact ⟨t0,h1,h2,h3,h4,h5,h6,h7,h8,h9 _ (posH_pos ha _) _⟩
  · exact fun i => scale_along P D ha AA ρ μ R b hab i σ φ dh (left i).1 (right i).1 hslice
  · exact fun i => time_along P D ha AA ρ μ R b i φ ds (left i).2.1 (right i).2.1 (tslice i)
  · exact fun i => space_along P D ha AA ρ μ R b hR i φ dx dxx dH
      (left i).2.2 (right i).2.2 xslice
#print axioms drift
end Physical
end Gen.Par
