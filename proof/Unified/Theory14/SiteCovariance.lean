import Unified.Theory14.SiteSupport

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {T : ℝ≥0} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]

theorem laplace_add (L : Model D) (x y w : ℤ → ℝ) :
    laplace L (x + y) w = laplace L x w * laplace L y w := by
  simp only [laplace, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, Real.exp_add]

theorem laplace_memLp (L : Model D) {Y : Ω → ℤ → ℝ} (my : Measurable Y)
    (pos : ∀ ω i, 0 ≤ Y ω i) {x : ℤ → ℝ} (hx : ∀ i ∈ D, 0 ≤ x i) :
    MemLp (fun ω => laplace L x (Y ω)) 2 P := by
  have hm : Measurable fun ω => laplace L x (Y ω) := by
    unfold laplace
    fun_prop
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  apply ae_of_all
  intro ω
  rw [← test_pack L hx (fun i _ => pos ω i)]
  exact bound_test L.hl _ _

/-- The supermultiplicative inequality used by lattice-dual, on the
same probability space and with the same terminal version. -/
theorem laplace_product (L : Model D) {Y : Ω → ℤ → ℝ} (my : Measurable Y)
    (pos : ∀ ω i, 0 ≤ Y ω i) {x y : ℤ → ℝ}
    (hx : ∀ i ∈ D, 0 ≤ x i) (hy : ∀ i ∈ D, 0 ≤ y i)
    (hc : 0 ≤ covariance (fun ω => laplace L x (Y ω)) (fun ω => laplace L y (Y ω)) P) :
    (∫ ω, laplace L x (Y ω) ∂P) * (∫ ω, laplace L y (Y ω) ∂P) ≤
      ∫ ω, laplace L (x + y) (Y ω) ∂P := by
  rw [covariance_eq_sub (laplace_memLp L my pos hx) (laplace_memLp L my pos hy)] at hc
  simp_rw [laplace_add]
  exact sub_nonneg.mp hc

/-- The original independently driven sites supply all tagged counts.
The safe-layer localization and path equations are separate inputs. -/
theorem SitePRM.localized_covariance [StandardBorelSpace Ω] (L : Model D)
    (hT : 0 < T) (f : ℤ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i)
    (N : ℤ → Ω → Measure Raw) (H : SitePRM P L T N)
    (τ : ℕ → Ω → WithTop ℝ≥0) (X U : ℕ → ℝ≥0 × Ω → ℤ → ℝ)
    (meas : ∀ n, ∀ i ∈ D, Measurable fun ω => X n (T,ω) i)
    (pos : ∀ n ω (r : ℝ≥0), (r : WithTop ℝ≥0) < τ n ω → ∀ i ∈ D, 0 ≤ X n (r,ω) i)
    (left : ∀ n ω (r : ℝ≥0), 0 < r → (r : WithTop ℝ≥0) ≤ τ n ω → ∀ i ∈ D,
      Tendsto (fun t => X n (t,ω) i) (𝓝[<] r) (𝓝 (U n (r,ω) i)))
    (consistent : ∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω →
      ∀ k ≥ n, X k (T,ω) = X n (T,ω))
    (initial : ∀ n, ∀ᵐ ω ∂P, ∀ i ∈ D, X n (0,ω) i = f i)
    (hd : ∀ n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ n ω →
      Dynamics L T (points D N ω) (pack D (X n (0,ω)))
        (sample D (X n) ω) (sample D (U n) ω))
    (localize : ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < τ n ω ∧
      (arrivals L N (τ n) (U n) ω).Finite) :
    ∃ Y : Ω → ℤ → ℝ, Measurable Y ∧ (∀ ω i, 0 ≤ Y ω i) ∧
      (∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω → ∀ i ∈ D, Y ω i = X n (T,ω) i) ∧
      ∀ x y : ℤ → ℝ, (∀ i ∈ D, 0 ≤ x i) → (∀ i ∈ D, 0 ≤ y i) →
        0 ≤ covariance (fun ω => laplace L x (Y ω)) (fun ω => laplace L y (Y ω)) P ∧
        (∫ ω, laplace L x (Y ω) ∂P) * (∫ ω, laplace L y (Y ω) ∂P) ≤
          ∫ ω, laplace L (x + y) (Y ω) ∂P := by
  obtain ⟨Y,my,py,agree,hcov⟩ := Dual.localized_covariance L hT f hf N H.input τ X U
    meas pos left consistent initial hd localize
  refine ⟨Y,my,py,agree,?_⟩
  intro x y hx hy
  have hc := hcov x y hx hy
  exact ⟨hc,laplace_product L my py hx hy hc⟩

end Unified.Theory14.Dual
