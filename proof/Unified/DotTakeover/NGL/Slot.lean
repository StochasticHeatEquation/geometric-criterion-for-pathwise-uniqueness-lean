import Unified.DotTakeover.NGL.Result
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {n : ℕ} {T t : ℝ≥0} [F.IsRightContinuous] [F.IsComplete P]

theorem slot_mean {ν : Measure (Ω × ℝ)} [IsFiniteMeasure ν] {C : ℝ}
    {A : Ω × ℝ → ℝ} (hm : Measurable A) (hb : ∀ᵐ v ∂ν, ‖A v‖ ≤ C)
    (hp : ∀ᵐ v ∂ν, ((preState X v).mass:ℝ) ≤ n)
    (hs : ∀ j, SmoothSum (R j))
    (ht : TendstoUniformly (fun j (v : ℝ × ℝ) => slot (R j) v.1 v.2)
      (fun v => slot K v.1 v.2) atTop)
    (hi : ∀ j, Integrable (fun v => heatSlot (R j) (preState X v)) ν) :
    (∀ j, Integrable (fun v => A v * heatSlot (R j) (preState X v)) ν) ∧
    Integrable (fun v => A v * heatSlot K (preState X v)) ν ∧
    Tendsto (fun j => ∫ v, A v * heatSlot (R j) (preState X v) ∂ν)
      atTop (𝓝 (∫ v, A v * heatSlot K (preState X v) ∂ν)) := by
  have hu := fun j => (hs j).slot_smooth
  obtain ⟨D,hd⟩ := uniform_square_bound hu ht
  have hj (j) := (hi j).bdd_mul hm.aestronglyMeasurable hb
  refine ⟨hj,(heatSlot_mean (preState X) hp hs ht hi).1.bdd_mul hm.aestronglyMeasurable hb,?_⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => |C| * (‖(1/2:ℝ)‖ * (|D| * (n:ℝ)^2)))
    (Eventually.of_forall fun j => (hj j).1) ?_ (integrable_const _) ?_
  · filter_upwards [hd] with j h
    filter_upwards [hb,hp] with v hv hv'
    rw [heatSlot,norm_mul,norm_mul]
    refine mul_le_mul (hv.trans (le_abs_self _)) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (by positivity) (abs_nonneg _)
    exact (square_bound h _).trans (mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) hv' 2) (sq_nonneg _) (abs_nonneg _))
  · filter_upwards with v
    have ht' (y z) : Tendsto (fun j => slot (R j) y z) atTop (𝓝 (slot K y z)) :=
      Metric.tendsto_nhds.mpr fun ε hε =>
        (Metric.tendstoUniformly_iff.mp ht ε hε).mono fun j hj => by
          rw [dist_comm]; exact hj (y,z)
    exact ((square_limit hu hd ht' (preState X v)).const_mul (1/2:ℝ)).const_mul (A v)

theorem coeff_bound (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) :
    let A := coeff u (Bsharp x₀ β p) h k x
    Measurable A ∧ ∃ C, ∀ᵐ v ∂stopped P (shapeStop X u a (2*γ) n T t), ‖A v‖ ≤ C := by
  intro A
  have hz := weightedMass_measurable S.paths.predictable (weight_measurable (ha.trans_le hh) k x)
  obtain ⟨_,hm,_,M,hM,hb⟩ := Bsharp_regular hx hβ p
  obtain ⟨d,_,hd,_,hw⟩ := stopped_window S.paths ha hh (2*γ) |x| k hn T t
  refine ⟨(hm.comp hz).div hz,M/d,?_⟩
  filter_upwards [hw] with v hv
  have hz' := (hv h ⟨hh,le_rfl⟩ x le_rfl).1.1
  have hp := hd.trans_le hz'
  unfold A coeff
  dsimp only
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (hb _ hp).1 hp.le).trans
    (div_le_div_of_nonneg_left hM hd hz')

theorem fixed_smoothing (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) (ht : Approx R K)
    (hs : ∀ j, SmoothSum (R j))
    (h₁ : TendstoUniformly (fun j (v : ℝ × ℝ) => slot (weightedKernel h k x (R j)) v.1 v.2)
      (fun v => slot (weightedKernel h k x K) v.1 v.2) atTop)
    (h₂ : TendstoUniformly (fun j (v : ℝ × ℝ) =>
      slot (transposeK (weightedKernel h k x (R j))) v.1 v.2)
      (fun v => slot (transposeK (weightedKernel h k x K)) v.1 v.2) atTop) :
    let σ := shapeStop X u a (2*γ) n T t
    let B := Bsharp x₀ β p
    Result P μ X u γ σ t B i c h k x K (∫ v, slotTerm X u B h k x K v ∂stopped P σ) := by
  intro σ B
  let ν := stopped P σ
  let A := coeff u B h k x
  let U := fun j => weightedKernel h k x (R j)
  let V := weightedKernel h k x K
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have : IsFiniteMeasure ν := stopped_finite hσ (t := t) (fun _ => min_le_left ..)
  obtain ⟨hm,C,hb⟩ := coeff_bound S ha hn T t hh k x hx hβ p
  have hp : ∀ᵐ v ∂ν, ((preState X v).mass:ℝ) ≤ n :=
    (stopped_state S.paths ha (2*γ) n T t).mono fun _ hv => hv.1
  have hi (j) := gaussian_heat_tensor S ha n T t h k x (hs j)
  have hu (j) : SmoothSum (U j) := NG.weighted_smooth (hs j) h k x
  obtain ⟨i₁,l₁,t₁⟩ := slot_mean (K := V) hm hb hp hu h₁ (fun j => (hi j).2.1)
  obtain ⟨i₂,l₂,t₂⟩ := slot_mean (K := transposeK V) (R := fun j => transposeK (U j))
    hm hb hp (fun j => (hu j).swap) h₂ (fun j => (hi j).2.2.1)
  have eq (K) : slotTerm X u B h k x K = fun v =>
      A v * heatSlot (weightedKernel h k x K) (preState X v) +
      A v * heatSlot (transposeK (weightedKernel h k x K)) (preState X v) := by
    funext v; exact mul_add ..
  have hi' (j) : Integrable (slotTerm X u B h k x (R j)) ν := by
    rw [eq]; exact (i₁ j).add (i₂ j)
  have he (j) := finite_result S ha hn T t hh hc k x hx hβ p (hs j) i (hi' j)
  refine result_limit S ha hn T t hh hc k x hx hβ p i ht ?_ he
  rw [eq,integral_add l₁ l₂]
  exact (t₁.add t₂).congr fun j => by
    rw [eq]
    exact (integral_add (i₁ j) (i₂ j)).symm

end Unified.NGL
