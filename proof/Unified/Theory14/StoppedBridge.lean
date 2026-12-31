import Unified.Theory14.Axis

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {T : ℝ≥0} {Ω : Type} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

def mass (L : Model D) (x : ℤ → ℝ) := L.l * ∑ i ∈ D, x i

/-- Terms used from the localization conclusion. In particular Z is the
same integrable mass that was estimated at the stopped levels. -/
def Localized (L : Model D) (P : Measure Ω) (T : ℝ≥0) (f : ℤ → ℝ)
    (N : ℤ → Ω → Measure Raw) (τ : ℕ → Ω → WithTop ℝ≥0)
    (X U : ℕ → ℝ≥0 × Ω → ℤ → ℝ) (Z : Ω → ℝ) : Prop :=
  Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ mass L f ∧
    ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < τ n ω ∧ Z ω = mass L (X n (T,ω)) ∧
      (arrivals L N (τ n) (U n) ω).Finite

/-- Projection of the stopped data and the localization witness.
The same version Y carries the terminal mass estimate and both tests. -/
theorem stopped_covariance [StandardBorelSpace Ω] (L : Model D)
    (hT : 0 < T) (f : ℤ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i)
    (N : ℤ → Ω → Measure Raw) (H : SitePRM P L T (positive N))
    (τ : ℕ → Ω → WithTop ℝ≥0) (X U : ℕ → ℝ≥0 × Ω → ℤ → ℝ)
    (adapted : ∀ n (s : ℝ≥0), ∀ i ∈ D, Measurable[F s] (fun ω => X n (s,ω) i))
    (before : ∀ n ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ n ω → ∀ i ∈ D, 0 ≤ X n (s,ω) i)
    (left : ∀ n ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ n ω → ∀ i ∈ D,
      Tendsto (fun r => X n (r,ω) i) (𝓝[<] s) (𝓝 (U n (s,ω) i)))
    (hc : ∀ n, ∀ᵐ ω ∂P, changes L N (τ n) (X n) (U n) ω)
    (consistent : ∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω →
      ∀ k ≥ n, X k (T,ω) = X n (T,ω))
    (initial : ∀ n, ∀ᵐ ω ∂P, ∀ i ∈ D, X n (0,ω) i = f i)
    (eqn : ∀ n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ n ω →
      Coordinates L T N (τ n) (X n) (U n) ω)
    (Z : Ω → ℝ) (hl : Localized L P T f N τ X U Z) :
    ∃ Y : Ω → ℤ → ℝ, Measurable Y ∧ (∀ ω i, 0 ≤ Y ω i) ∧
      (∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω → ∀ i ∈ D, Y ω i = X n (T,ω) i) ∧
      (∀ᵐ ω ∂P, mass L (Y ω) = Z ω) ∧ Integrable (fun ω => mass L (Y ω)) P ∧
      (∫ ω, mass L (Y ω) ∂P) ≤ mass L f ∧
      ∀ x y : ℤ → ℝ, (∀ i ∈ D, 0 ≤ x i) → (∀ i ∈ D, 0 ≤ y i) →
        0 ≤ covariance (fun ω => laplace L x (Y ω)) (fun ω => laplace L y (Y ω)) P ∧
        (∫ ω, laplace L x (Y ω) ∂P) * (∫ ω, laplace L y (Y ω) ∂P) ≤
          ∫ ω, laplace L (x + y) (Y ω) ∂P := by
  obtain ⟨hi,hmean,loc⟩ := hl
  have meas (n : ℕ) (i : ℤ) (hi : i ∈ D) : Measurable fun ω => X n (T,ω) i :=
    (adapted n T i hi).mono (F.le T) le_rfl
  have hd (n : ℕ) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ n ω →
      Dynamics L T (points D (positive N) ω) (pack D (X n (0,ω)))
        (sample D (X n) ω) (sample D (U n) ω) := by
    filter_upwards [H.legal_ae,hc n,eqn n] with ω hlegal hchange heq safe
    exact (heq safe).positive_axis.dynamics safe hlegal (before n ω) (left n ω)
      hchange.positive_axis
  have hfin : ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < τ n ω ∧
      (arrivals L (positive N) (τ n) (U n) ω).Finite := by
    filter_upwards [loc] with ω hw
    obtain ⟨n,hn,_,harr⟩ := hw
    exact ⟨n,hn,by rwa [arrivals_positive]⟩
  obtain ⟨Y,my,py,agree,tests⟩ := H.localized_covariance L hT f hf (positive N) τ X U
    meas before left consistent initial hd hfin
  have he : (fun ω => mass L (Y ω)) =ᵐ[P] Z := by
    filter_upwards [loc,agree] with ω hw ha
    obtain ⟨n,hn,he,_⟩ := hw
    rw [he,mass,mass,Finset.sum_congr rfl (ha n hn)]
  exact ⟨Y,my,py,agree,he,hi.congr he.symm,(integral_congr_ae he).trans_le hmean,tests⟩

end Unified.Theory14.Dual
