import Unified.Theory09.SharpProducts

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

/-- A bounded measurable physical two-point kernel. -/
def boundedKernel (K : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  Measurable (Function.uncurry K) ∧ ∀ y z, |K y z| ≤ B

theorem boundedKernel.integrable (hb : boundedKernel K B) (ν : FiniteMeasure ℝ) :
    Integrable (fun p => K p.1 p.2) ((ν : Measure ℝ).prod (ν : Measure ℝ)) :=
  Integrable.of_bound hb.1.aestronglyMeasurable B
    (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hb.2 _ _))

def leftSquare (u : Paths.Field Ω) (K : ℝ → ℝ → ℝ) (p : Ω × ℝ) :=
  ∫ y, (∫ z, K y z * leftField u p z) * leftField u p y

theorem leftSquare_meas (hu : Paths.PredictableField F.predictable u)
    (hm : Measurable (Function.uncurry K)) : Measurable (leftSquare u K) := by
  have hd := measurable_leftField hu
  have hi : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ =>
      K p.1.2 p.2 * leftField u p.1.1 p.2) :=
    (hm.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hd.comp (measurable_fst.fst.prodMk measurable_snd))
  have he := ((hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).mul hd
  exact (he.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

omit [IsProbabilityMeasure P] in
theorem stopped_pairs (H : Paths.PathData P F 2 μ X u)
    (σ : Ω → WithTop ℝ≥0) (hb : boundedKernel K B) :
    (fun p => squarePair K (preState X p)) =ᵐ[stopped P σ] leftSquare u K := by
  filter_upwards [stopped_left H σ] with p hp
  rw [squarePair,integral_prod _ (hb.integrable (preState X p)),← hp]
  unfold weightedMass leftSquare
  apply integral_congr_ae
  filter_upwards with y
  rw [← hp]
  rfl

omit [IsProbabilityMeasure P] in
theorem stopped_offdiag (H : Paths.PathData P F 2 μ X u) (σ : Ω → WithTop ℝ≥0) :
    ∀ᵐ p ∂stopped P σ, ∀ᵐ q ∂(preState X p : Measure ℝ).prod (preState X p : Measure ℝ),
      q.1 ≠ q.2 := by
  apply ae_restrict_of_ae
  filter_upwards [H.leftDensity] with p hp
  rw [preState,hp,Paths.densityMeasure]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd).compl).mpr ?_
  filter_upwards with y
  rw [ae_iff]
  rw [show {a : ℝ | ¬ y ≠ a} = {y} by ext a; simp [eq_comm]]
  exact measure_singleton _

variable [F.IsRightContinuous] [F.IsComplete P]

theorem stopped_kernel (H : Paths.PathData P F 2 μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hb : boundedKernel K B) :
    let ν := stopped P (shapeStop X u a j n T t)
    Integrable (fun p => squarePair K (preState X p)) ν ∧
      ∀ᵐ p ∂ν, ‖squarePair K (preState X p)‖ ≤ B*(n:ℝ)^2 := by
  intro ν
  have : IsFiniteMeasure ν := stopped_finite (shapeStop_time H ha j n T t) (t := t)
    (fun _ => min_le_left ..)
  have hd : ∀ᵐ p ∂ν, ‖squarePair K (preState X p)‖ ≤ B*(n:ℝ)^2 := by
    filter_upwards [stopped_state H ha j n T t] with p hp
    exact (square_bound hb.2 _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) hp.1 2) ((abs_nonneg _).trans (hb.2 0 0)))
  exact ⟨Integrable.of_bound ((leftSquare_meas H.predictable hb.1).aestronglyMeasurable.congr
    (stopped_pairs H _ hb).symm) _ hd,hd⟩

theorem stopped_kernel_limit (H : Paths.PathData P F 2 μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) {R : ℝ → ℝ → ℝ → ℝ}
    (hb : ∀ η, 0 < η → boundedKernel (R η) B)
    (ht : ∀ y z, y ≠ z → Tendsto (fun η => R η y z) (𝓝[>] (0:ℝ)) (𝓝 (K y z))) :
    let ν := stopped P (shapeStop X u a j n T t)
    Tendsto (fun η => ∫ p, squarePair (R η) (preState X p) ∂ν) (𝓝[>] (0:ℝ))
      (𝓝 (∫ p, squarePair K (preState X p) ∂ν)) := by
  intro ν
  have : IsFiniteMeasure ν := stopped_finite (shapeStop_time H ha j n T t) (t := t)
    (fun _ => min_le_left ..)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B*(n:ℝ)^2)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (stopped_kernel H ha j n T t (hb η hη)).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (stopped_kernel H ha j n T t (hb η hη)).2
  · filter_upwards [stopped_offdiag H (shapeStop X u a j n T t)] with p hp
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      ?_ ?_ (integrable_const _) (hp.mono fun q hq => ht _ _ hq)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hb η hη).1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact .of_forall fun _ => (Real.norm_eq_abs _).le.trans ((hb η hη).2 _ _)

end Unified.Theory09
