import Unified.Theory09.TensorRule

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

theorem SmoothSum.bounded {K : ℝ → ℝ → ℝ} (h : SmoothSum K) :
    ∃ B : ℝ, ∀ x y, |K x y| ≤ B := by
  induction h with
  | pure f g hf hg kf kg =>
    obtain ⟨A,hA⟩ := kf.exists_bound_of_continuous hf.continuous
    obtain ⟨B,hB⟩ := kg.exists_bound_of_continuous hg.continuous
    refine ⟨A*B,fun x y => ?_⟩
    rw [← Real.norm_eq_abs,norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA 0))
  | add _ _ i j =>
    obtain ⟨A,hA⟩ := i
    obtain ⟨B,hB⟩ := j
    exact ⟨A+B,fun x y => (abs_add_le ..).trans (add_le_add (hA x y) (hB x y))⟩

theorem square_bound {K : ℝ → ℝ → ℝ} {B : ℝ} (h : ∀ x y, |K x y| ≤ B)
    (ν : FiniteMeasure ℝ) :
    ‖squarePair K ν‖ ≤ B * (ν.mass:ℝ)^2 := by
  refine (norm_integral_le_of_norm_le_const (f := fun p : ℝ × ℝ => K p.1 p.2) (C := B)
    (.of_forall fun p => (Real.norm_eq_abs _).le.trans (h p.1 p.2))).trans_eq ?_
  rw [Measure.real,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,← FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal,sq]

theorem square_limit {K : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {B : ℝ}
    (hi : ∀ i, SmoothSum (K i)) (hb : ∀ᶠ i in atTop, ∀ x y, |K i x y| ≤ B)
    (ht : ∀ x y, Tendsto (fun i => K i x y) atTop (𝓝 (G x y))) (ν : FiniteMeasure ℝ) :
    Tendsto (fun i => squarePair (K i) ν) atTop (𝓝 (squarePair G ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (.of_forall fun i => ((hi i).square_integrable ν).aestronglyMeasurable) ?_
    (integrable_const _) (.of_forall fun p => ht _ _)
  filter_upwards [hb] with i h
  exact .of_forall fun p => (Real.norm_eq_abs _).le.trans (h _ _)

theorem square_mean_limit {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (Y : Ω → FiniteMeasure ℝ) {M : ℝ} (hm : ∀ᵐ p ∂Q, ((Y p).mass:ℝ) ≤ M)
    {K : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {B : ℝ}
    (hi : ∀ i, SmoothSum (K i)) (hb : ∀ᶠ i in atTop, ∀ x y, |K i x y| ≤ B)
    (ht : ∀ x y, Tendsto (fun i => K i x y) atTop (𝓝 (G x y)))
    (hI : ∀ i, Integrable (fun p => squarePair (K i) (Y p)) Q) :
    Integrable (fun p => squarePair G (Y p)) Q ∧
      Tendsto (fun i => ∫ p, squarePair (K i) (Y p) ∂Q) atTop
        (𝓝 (∫ p, squarePair G (Y p) ∂Q)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb.exists.choose_spec 0 0)
  have hd (p) (hp : ((Y p).mass : ℝ) ≤ M) :
      ∀ᶠ i in atTop, ‖squarePair (K i) (Y p)‖ ≤ B*M^2 := by
    filter_upwards [hb] with i h
    exact (square_bound h _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) hp 2) hB)
  have ht' : ∀ᵐ p ∂Q, Tendsto (fun i => squarePair (K i) (Y p)) atTop
      (𝓝 (squarePair G (Y p))) := .of_forall fun p => square_limit hi hb ht (Y p)
  constructor
  · refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (hI i).aestronglyMeasurable) ht') (B*M^2) ?_
    filter_upwards [hm,ht'] with p hp ht''
    exact le_of_tendsto ht''.norm (hd p hp)
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => B*M^2)
      (.of_forall fun i => (hI i).aestronglyMeasurable) ?_ (integrable_const _) ht'
    filter_upwards [hb] with i h
    filter_upwards [hm] with p hp
    exact (square_bound h _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) hp 2) hB)

theorem uniform_square_bound {K : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hi : ∀ i, SmoothSum (K i))
    (ht : TendstoUniformly (fun i (p : ℝ × ℝ) => K i p.1 p.2)
      (fun p => G p.1 p.2) atTop) :
    ∃ B : ℝ, ∀ᶠ i in atTop, ∀ x y, |K i x y| ≤ B := by
  have he := Metric.tendstoUniformly_iff.mp ht 1 one_pos
  obtain ⟨i,hi'⟩ := he.exists
  obtain ⟨B,hB⟩ := (hi i).bounded
  refine ⟨B+2,?_⟩
  filter_upwards [he] with j hj
  intro x y
  have h₁ := hi' (x,y)
  have h₂ := hj (x,y)
  have h₃ := hB x y
  simp only [Real.dist_eq,abs_lt] at h₁ h₂
  rw [abs_le] at h₃ ⊢
  constructor <;> linarith

theorem heatSlot_mean {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (Y : Ω → FiniteMeasure ℝ) {M : ℝ} (hm : ∀ᵐ p ∂Q, ((Y p).mass:ℝ) ≤ M)
    {K : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} (hi : ∀ i, SmoothSum (K i))
    (ht : TendstoUniformly (fun i (p : ℝ × ℝ) => slot (K i) p.1 p.2)
      (fun p => slot G p.1 p.2) atTop)
    (hI : ∀ i, Integrable (fun p => heatSlot (K i) (Y p)) Q) :
    Integrable (fun p => heatSlot G (Y p)) Q ∧
      Tendsto (fun i => ∫ p, heatSlot (K i) (Y p) ∂Q) atTop
        (𝓝 (∫ p, heatSlot G (Y p) ∂Q)) := by
  have hd := fun i => (hi i).slot_smooth
  obtain ⟨_,hb⟩ := uniform_square_bound hd ht
  have hi' (i) : Integrable (fun p => squarePair (slot (K i)) (Y p)) Q := by
    refine ((hI i).const_mul 2).congr (.of_forall fun p => ?_)
    simp only [heatSlot]
    ring
  obtain ⟨h₁,h₂⟩ := square_mean_limit Y hm (G := slot G) hd hb
    (fun x y => ht.tendsto_at (x,y)) hi'
  refine ⟨h₁.const_mul _,?_⟩
  simp only [heatSlot,integral_const_mul]
  exact h₂.const_mul _

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem stopped_terminal_mass (H : Paths.PathData P F 2 μ X u)
    (a j : ℝ) (n : ℕ) (T t : ℝ≥0) :
    let σ := shapeStop X u a j n T t
    ∀ᵐ ω ∂P, ((X (endTime σ t ω) ω).mass:ℝ) ≤ (μ.mass:ℝ) + n := by
  intro σ
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  filter_upwards [H.gaussian rfl,H.cadlag,H.initial] with ω hc hd hi
  let s := endTime σ t ω
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs|hs
  · change ((X s ω).mass:ℝ) ≤ _
    rw [← hs,hi]
    exact le_add_of_nonneg_right (by positivity)
  have hl : (s : WithTop ℝ≥0) ≤ σ ω := (endTime_eq ht ω).le
  simp only [σ,shapeStop,le_min_iff,WithTop.coe_le_coe] at hl
  have he := Clock.left_mass_le hd hs hl.2.1
  rw [(hc.continuousAt.continuousWithinAt (s := Iic s)).leftLim_eq] at he
  exact he.trans (le_add_of_nonneg_left (by positivity))

end Unified.Theory09
