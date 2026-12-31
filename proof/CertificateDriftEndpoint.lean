import Complete16

open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
namespace Gen.Par.Physical.Endpoint

/-- The quotient N is applied only to functions vanishing at the origin.
Its continuous value there is the derivative times 17/25. -/
def quot (b : ℝ → ℝ) (v : ℝ) : ℝ :=
  if v = 0 then (17/25 : ℝ) * deriv b 0 else Gen.Par.N b v

theorem extension_at_zero {b : ℝ → ℝ} (h0 : b 0 = 0) (hb : DifferentiableAt ℝ b 0) :
    Tendsto (Gen.Par.N b) (𝓝[≠] (0:ℝ)) (𝓝 (quot b 0)) := by
  have e : Tendsto (fun x => b x / x) (𝓝[≠] (0:ℝ)) (𝓝 (deriv b 0)) := by
    have es : (fun x => b x / x) = _root_.slope b 0 := by
      funext x
      rw [slope_def_field,h0,sub_zero,sub_zero]
    rw [es]
    exact hasDerivAt_iff_tendsto_slope.mp hb.hasDerivAt
  have t : Tendsto (fun x : ℝ => (17/25:ℝ)*(1-x)) (𝓝[≠] (0:ℝ)) (𝓝 ((17/25:ℝ)*(1-0))) :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have en : Gen.Par.N b = fun x => (17/25:ℝ)*(1-x)*(b x / x) := by
    funext x
    rw [Gen.Par.N,mul_div_assoc]
  rw [en]
  simpa only [quot,ite_true,sub_zero,mul_one] using t.mul e

def paperShape (P : Gen.Par) (A : Suite) (M : Stats) (σ v : ℝ) : ℝ :=
  P.drift A M σ v +
    P.noise M (P.d*quot (CertSign.D A.S) v) (P.d^2*quot (CertSign.D (CertSign.D A.S)) v)
    (P.d*quot (CertSign.D A.B) v) (quot A.J v)
    (P.d*quot (CertSign.D A.J) v) (P.d^2*quot (CertSign.D (CertSign.D A.J)) v)
    (P.d*quot (CertSign.D A.W) v) (P.d^2*quot (CertSign.D (CertSign.D A.W)) v)

def paperSign (P : Gen.Par) (A : Suite) (σ : ℝ) :=
  ∀ n : ℝ → ℝ, Measurable n → (∀ t, 0 ≤ n t) → IsProbabilityMeasure (ac n) →
    Integrable (fun t => n t^2) → Integrable (fun t => t^2*n t) →
    ∀ v ∈ Icc (0:ℝ) 1, paperShape P A (stats (ac n) (P.mu n) n) σ v ≤ 0

theorem positive_shape (P : Gen.Par) (A : Suite) (M : Stats) (σ : ℝ) {v : ℝ} (hv : 0 < v) :
    paperShape P A M σ v = P.shape A M σ v := by
  simp only [paperShape,quot,ite_eq_right hv.ne',Gen.Par.shape,Gen.Par.noiseN]

theorem paper_sign (P : Gen.Par) (A : Suite) {σ : ℝ} (h : paperSign P A σ) :
    P.ShapeSign A σ := by
  rintro n ⟨m,p,g,b,k⟩ v hv
  rw [← positive_shape P A _ _ hv.1]
  exact h n m p g b k v ⟨hv.1.le,hv.2⟩

variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)

local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

theorem positive_box (S : PowerData μ F γ ν X u) (pa : P.α = alpha S) (pj : P.j = alpha S*γ)
    (σ : ℝ) (sign : P.ShapeSign (suiteOf s j₀ w b₀ f hj) σ)
    (p : TXH → ℝ) (ready : SmoothBoxGoal p) :
    DistributionSign P μ X s j₀ w b₀ f σ p := by
  obtain ⟨a,b,R,T,K,ha,hab,hr,ht,hs,box,bd⟩ := ready
  obtain ⟨ia,ib,ic⟩ := bd μ σ
  let B : ℝ × ℝ → ℝ → ℝ := fun y t =>
    expected P (suiteOf s j₀ w b₀ f hj) μ X a ha σ (φ₀ p) (φh p) (φs p) (φxx p) y.1 y.2 t
  have inner : (∫ y, (∫ t, B y t ∂clockVol T) ∂(space R).prod (cut a b)) ≤ 0 :=
    window_drift P ha s j₀ w b₀ f hj S pa pj hab.le hr.le box sign ia ib ic
  refine enlarge B (expectation_form P μ X s j₀ w b₀ f σ p) a b R T ha
    (fun y t h => expectation_eq P ha s j₀ w b₀ f hj σ p y t h) ?_ inner
  intro y t n
  have e : (t,y) ∈ tsupport p := by
    by_contra off
    exact n (expectation_out P s j₀ w b₀ f σ p y t off)
  obtain ⟨gt,gx,gh⟩ := hs _ e
  exact ⟨⟨gt.1,gt.2.le⟩,⟨gx.1,gx.2.le⟩,⟨gh.1,gh.2.le⟩⟩

/-- The positive-coordinate restriction of the closed paper inequality
suffices. No value of the raw quotient at zero is needed. -/
theorem positive_drift (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ)
    (σ : ℝ) (sign : P.ShapeSign (suiteOf s j₀ w b₀ f hj) σ) :
    UniformValues P s j₀ w b₀ f ∧ TestDistribution P μ X s j₀ w b₀ f σ :=
  ⟨original_bounds P s j₀ w b₀ f hj,
    fun p sm cp hp ip => positive_box P s j₀ w b₀ f hj S pa pj σ sign p (smooth_tests p sm cp hp ip)⟩

/-- The closed interval statement with N at zero given by continuous extension.
The supplied polynomials are S, J, P₀, b_B, b_F in that order. -/
theorem certificate_drift_closed (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ) (σ : ℝ)
    (_ds : s.natDegree ≤ 17) (_db : b₀.natDegree ≤ 17) (_df : f.natDegree ≤ 17)
    (_dj : j₀.natDegree ≤ 17) (_dw : w.natDegree ≤ 17)
    (sign : ∀ n : ℝ → ℝ, Measurable n → (∀ t, 0 ≤ n t) → IsProbabilityMeasure (ac n) →
      Integrable (fun t => n t^2) → Integrable (fun t => t^2*n t) →
      ∀ v ∈ Icc (0:ℝ) 1, paperShape P (suiteOf s j₀ w b₀ f hj) (stats (ac n) (P.mu n) n) σ v ≤ 0) :
    UniformValues P s j₀ w b₀ f ∧
    ∀ p : TXH → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∀ q, 0 ≤ p q) → (∀ q ∈ tsupport p, 0 < q.1 ∧ 0 < q.2.2) →
      (∫ y, (∫ t, expectation_form P μ X s j₀ w b₀ f σ p y t)
        ∂(volume : Measure ℝ).prod volume) ≤ 0 :=
  positive_drift P s j₀ w b₀ f hj S pa pj σ (paper_sign P _ sign)

end Gen.Par.Physical.Endpoint
