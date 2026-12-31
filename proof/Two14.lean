import Inner14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

def ScaleFace (a b : ℝ) (φ dh : Test) (t x : ℝ) :=
  (∀ r ∈ Icc a b, HasDerivAt (φ t x) (dh t x r) r) ∧
    IntervalIntegrable (dh t x) volume a b ∧ φ t x a = 0 ∧ φ t x b = 0

def SpaceFace (R : ℝ) (φ dx dxx : Test) (t h : ℝ) :=
  (∀ x ∈ Icc (-R) R, HasDerivAt (fun y => φ t y h) (dx t x h) x) ∧
  (∀ x ∈ Icc (-R) R, HasDerivAt (fun y => dx t y h) (dxx t x h) x) ∧
    IntervalIntegrable (fun y => dxx t y h) volume (-R) R ∧
    φ t (-R) h = 0 ∧ φ t R h = 0 ∧ dx t (-R) h = 0 ∧ dx t R h = 0

structure TestBox (a b R T : ℝ) (φ dh ds dx dxx : Test) (K : ℝ) : Prop where
  h : ∀ t x, ScaleFace a b φ dh t x
  x : ∀ t h, SpaceFace R φ dx dxx t h
  t : ∀ x h, TimeFace T φ ds x h
  pos : ∀ t x h, 0 ≤ φ t x h
  k : 0 ≤ K
  bd : ∀ t x h, |φ t x h| ≤ K
  meas : Measurable (fun q : ℝ × ℝ × ℝ => φ q.1 q.2.1 q.2.2)

variable {φ dh ds dx dxx : Test} {K σ : ℝ}
theorem two_eq (hab : a ≤ b) (hr : 0 ≤ R) (i : ℕ)
    (test : TestBox a b R D.T φ dh ds dx dxx K)
    (good : ∀ᵐ z ∂ST μ D.T, Good D ρ z)
    (ih : Integrable (hu P D ha A i σ φ dh) dV)
    (hx : Integrable (xu P D ha A i dxx) dV)
    (jh : Integrable (hv P D ha A ρ i σ φ) dV)
    (jx : Integrable (xv P D ha A ρ i φ) dV) :
    (∫ p, hu P D ha A i σ φ dh p ∂dV) = (∫ p, hv P D ha A ρ i σ φ p ∂dV) ∧
    (∫ p, xu P D ha A i dxx p ∂dV) = (∫ p, xv P D ha A ρ i φ p ∂dV) := by
  constructor
  · apply Along.eq (C:=ch μ D.T R a b)
    apply scale_along P D ha A ρ μ R b hab i σ φ dh ih jh
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae good] with y hy
    obtain ⟨d,l,e,g⟩ := test.h y.1.1 y.2
    exact ⟨d,fun r hr' => scale_at P ha A hy (ha.trans_le hr'.1) _,l,
      h_interval P ha A hy hab _,e,g⟩
  · apply Along.eq (C:=cx μ D.T R a b)
    apply space_along P D ha A ρ μ R b hr i φ dx dxx (xH P ha A D) hx jx
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae good] with y hy
    obtain ⟨d,dd,l,e⟩ := test.x y.1.1 y.2
    exact ⟨d,dd,fun x _ => (space_at P ha A hy _ _).1,fun x _ => (space_at P ha A hy _ _).2,
      l,x_interval P ha A hy hr _,e⟩
