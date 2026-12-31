import SHEUnified.LayerBudget
import SHEUnified.PoissonCorrelation

open MeasureTheory ProbabilityTheory Set Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Source.Lift
open scoped NNReal ENNReal

namespace SHEUnified

/-- Only the count law is taken on the Borel space. The chain may be
constructed on its completion and no pointwise lift of the path is needed. -/
theorem completed_path_covariance {Ω M : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace M] [StandardBorelSpace M] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Measure M} [SigmaFinite η] {A : Ω → Set M} (I : Input P η A)
    {d : ℕ} (S : Scheme d M) (f : State d) {v l : ℝ} (hv : 0 < v)
    (clock : M → ℝ) (flow : ℝ → ℝ → State d →o State d)
    {W : NullMeasurableSpace Ω P → State d} (mw : Measurable W)
    (simple : ∀ᵐ z ∂P, InjOn clock (A z))
    (paths : ∀ᵐ ω ∂P.completion, ∃ p : Unified.Theory14.Path S f v clock flow (A ω),
      W ω = p.state v) (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (W ω)) (fun ω => test l y (W ω)) P.completion := by
  let pr : NullMeasurableSpace Ω P → Ω := fun z => z
  have mp : Measurable pr := (measurable_id.nullMeasurable (μ := P)).measurable'
  have law : P.completion.map pr = P := by
    ext s hs
    rw [Measure.map_apply mp hs]
    rfl
  let V : Ω → State d := fun z => W z
  have hv' : NullMeasurable V P := mw
  have ma := hv'.aemeasurable
  let B := ma.mk V
  have mb : Measurable B := ma.measurable_mk
  have he : ∀ᵐ ω ∂P.completion, W ω = B (pr ω) := ma.ae_eq_mk
  have raw : ∀ᵐ z ∂P, ∃ p : Unified.Theory14.Path S f v clock flow (A z),
      B z = p.state v := by
    have hs : ∀ᵐ z ∂P, ∃ p : Unified.Theory14.Path S f v clock flow (A z),
        V z = p.state v := paths
    filter_upwards [hs,ma.ae_eq_mk] with z hz hz'
    obtain ⟨p,hp⟩ := hz
    exact ⟨p,hz'.symm.trans hp⟩
  have h := I.path_covariance S f hv clock flow mb simple raw hl x y
  have hm (w : State d) : Measurable (fun z => test l w (B z)) :=
    (measurable_test l w).comp mb
  have h' : 0 ≤ covariance (fun ω => test l x (B (pr ω)))
      (fun ω => test l y (B (pr ω))) P.completion := by
    rw [← covariance_map_fun (hm x).aestronglyMeasurable (hm y).aestronglyMeasurable
      mp.aemeasurable,law]
    exact h
  have av (w : State d) : (∫ ω, test l w (W ω) ∂P.completion) =
      ∫ ω, test l w (B (pr ω)) ∂P.completion :=
    integral_congr_ae (he.mono fun _ hω => congrArg (test l w) hω)
  unfold covariance at h' ⊢
  rw [av x,av y]
  refine h'.trans_eq (integral_congr_ae ?_)
  filter_upwards [he] with ω hω
  rw [hω]

/-- General marks with interlacing only specified on the completed space. -/
theorem completed_mark_correlation {Ω M : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace M] [StandardBorelSpace M] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Measure M} [SigmaFinite η] {v l : ℝ} (hv : 0 < v) (hl : 0 < l)
    {A : Ω → Set (ℝ × M)} (I : Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    {d : ℕ} (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (V U : NullMeasurableSpace Ω P → ℝ → State d) (hm : Measurable fun ω => V ω v)
    (he : ∀ᵐ ω ∂P.completion, Interlaces S f v Prod.fst F (A ω) (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P.completion, (acceptedSet S v Prod.fst (A ω) (U ω)).Finite)
    (x y : State d) :
    0 ≤ covariance (fun ω => test l x (V ω v)) (fun ω => test l y (V ω v)) P.completion := by
  refine completed_path_covariance I S f hv Prod.fst F hm (poisson_time_simple I) ?_ hl x y
  filter_upwards [he,hf] with ω h fin
  exact ⟨h.path fin,rfl⟩

/-- The canonical layer simulation gives all tests on the completed
space of the driving noise, with one terminal state independent of x,y. -/
theorem canonical_layer_correlation {D : Finset ℤ} (L : Model D) {T : ℝ≥0} (hT : 0 < T)
    (f : ℤ → ℝ) {R : ℕ → ℝ}
    {τ : ℕ → Outcome D (fullIntensity L T) → WithTop ℝ≥0}
    {X U : ℕ → ℝ≥0 × Outcome D (fullIntensity L T) → ℤ → ℝ}
    (C : ∀ n, R3.StoppedChain L T (prob D (fullIntensity L T))
      (usual (prob D (fullIntensity L T))
        (recorded (projection_preserving D (fullIntensity L T)).measurable))
      (driver (projection D (fullIntensity L T))) f (R n) (τ n) (X n) (U n))
    (hit : ∀ n ω, τ n ω ≤ (T : WithTop ℝ≥0) → R n ≤ mass L (X n (T,ω)))
    (high : ∀ b : ℝ, ∃ n, b < R n)
    (init : ∀ n, ∀ᵐ ω ∂prob D (fullIntensity L T), (T : WithTop ℝ≥0) < τ n ω →
      ∀ i ∈ D, X n (0,ω) i = f i)
    (eqn : ∀ n, ∀ᵐ ω ∂prob D (fullIntensity L T), (T : WithTop ℝ≥0) < τ n ω →
      Coordinates L T (driver (projection D (fullIntensity L T))) (τ n) (X n) (U n) ω) :
    let δ := fullIntensity L T
    let Q := prob D δ
    ∃ Y : Outcome D δ → ℤ → ℝ, Measurable Y ∧ (∀ ω i, 0 ≤ Y ω i) ∧
      (∀ᵐ ω ∂Q, ∀ n, (T : WithTop ℝ≥0) < τ n ω → ∀ i ∈ D, Y ω i = X n (T,ω) i) ∧
      Integrable (fun ω => mass L (Y ω)) Q ∧ (∫ ω, mass L (Y ω) ∂Q) ≤ mass L f ∧
      ∀ x y : ℤ → ℝ, (∀ i ∈ D, 0 ≤ x i) → (∀ i ∈ D, 0 ≤ y i) →
        0 ≤ covariance (fun ω => laplace L x (Y ω)) (fun ω => laplace L y (Y ω)) Q ∧
        (∫ ω, laplace L x (Y ω) ∂Q) * (∫ ω, laplace L y (Y ω) ∂Q) ≤
          ∫ ω, laplace L (x+y) (Y ω) ∂Q := by
  let δ := fullIntensity L T
  let Q := prob D δ
  have hp := projection_preserving D (fullIntensity L T)
  obtain ⟨W,mw,hw,hi,hmean,hpath⟩ := layer_path_limit hT (axis_pull hp).toSite
    (usual_positive_input hp) C hit high init eqn
  let Y := fun ω => ext0 (W ω)
  have my : Measurable Y := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ D
    · simp only [Y,ext0,dite_eq_left hi]
      exact ((measurable_pi_apply _).comp mw).coe_nnreal_real
    · simp only [Y,ext0,dite_eq_right hi]
      exact measurable_const
  have py : ∀ ω i, 0 ≤ Y ω i := fun _ _ => ext0_nonneg _ _
  refine ⟨Y,my,py,?_,hi,hmean,?_⟩
  · filter_upwards [hw] with ω h n hn i hi
    change ext0 (W ω) i = _
    rw [h n hn,pack_ext0 ((C n).before ω T hn).1,ite_eq_left hi]
  intro x y hx hy
  letI : StandardBorelSpace (Source.Space D) := Source.space_standard D
  have I := (Source.restricted L T).input
  have hc : 0 ≤ covariance (fun ω => laplace L x (Y ω)) (fun ω => laplace L y (Y ω)) Q := by
    dsimp only [Y]
    simp_rw [laplace_ext L _ hx,laplace_ext L _ hy]
    exact completed_path_covariance I (scheme L) (pack D f) (NNReal.coe_pos.mpr hT) time
      (flow L) mw (simple I) hpath L.hl _ _
  exact ⟨hc,laplace_product L my py hx hy hc⟩

end SHEUnified
