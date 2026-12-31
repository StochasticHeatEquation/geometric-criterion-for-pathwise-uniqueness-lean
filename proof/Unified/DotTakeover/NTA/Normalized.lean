import Unified.DotTakeover.NTA.Measure
import Unified.DotTakeover.NTA.Weight

/-!
V8 normalized-tensor-approximation-proof. The paper kernel is F on ℝ².
There is no restriction to functions of the difference of the arguments.
All estimates and state assertions use the same sequence.
-/
noncomputable section
open Set Filter Topology MeasureTheory SheTheorem
open scoped ContDiff

namespace Unified.NTA
open Theory09

abbrev Kernel := ℝ → ℝ → ℝ

def BoundedDerivatives (F : Field2) : Prop :=
  ∃ B : ℝ, (∀ i p, |D i F p| ≤ B) ∧ (∀ i j p, |D i (D j F) p| ≤ B)

/-- One real sequence tending to zero bounds the absolute errors
simultaneously at every point and in all seven ordered slots. -/
def WeightedC2 (w : ℝ → ℝ) (F : Field2) (G : ℕ → Kernel) : Prop :=
  ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
    ∀ n, C2Error (d n) (weightedError w (G n) F)

structure Approximation (w : ℝ → ℝ) (F : Field2) (G : ℕ → Kernel) : Prop where
  sums : ∀ n, SmoothSum (G n)
  unit : ∀ n u v, |G n u v| ≤ 1
  jets : WeightedC2 w F G
  pointwise : ∀ u v, Tendsto (fun n => G n u v) atTop (𝓝 (F (u,v)))
  original : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ ≠ 0 →
    ∀ n, AtState w (G n) μ
  jump : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ ≠ 0 →
    ∀ (b y : ℝ), 0 ≤ b → ∀ n,
    (∫ t, w t ∂inserted μ b y) = (∫ t, w t ∂μ) + b * w y ∧
    AtState w (G n) (inserted μ b y)

variable {F : Field2} {h x : ℝ} {w : ℝ → ℝ} {G : ℕ → Kernel}

theorem uniform_of_bound {T : ℕ → Field2} {H : Field2} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hb : ∀ n p, |T n p - H p| ≤ d n) :
    TendstoUniformly T H atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro e he
  filter_upwards [hd.eventually (gt_mem_nhds he)] with n hn
  intro p
  rw [dist_comm, Real.dist_eq]
  exact (hb n p).trans_lt hn

theorem WeightedC2.uniform (hj : WeightedC2 w F G) :
    let E := fun n => weightedError w (G n) F
    TendstoUniformly E (fun _ => 0) atTop ∧
    (∀ i, TendstoUniformly (fun n => D i (E n)) (fun _ => 0) atTop) ∧
    (∀ i j, TendstoUniformly (fun n => D i (D j (E n))) (fun _ => 0) atTop) := by
  obtain ⟨d,hd,hb⟩ := hj
  intro E
  refine ⟨uniform_of_bound hd ?_, fun i => uniform_of_bound hd ?_,
    fun i j => uniform_of_bound hd ?_⟩
  · intro n p
    rw [sub_zero]
    exact (hb n).val p
  · intro n p
    rw [sub_zero]
    exact (hb n).first i p
  · intro n p
    rw [sub_zero]
    exact (hb n).second i j p

theorem WeightedC2.at_point (hj : WeightedC2 w F G) (hw : ∀ y, 0 < w y) (u v : ℝ) :
    Tendsto (fun n => G n u v) atTop (𝓝 (F (u,v))) := by
  have h₀ : Tendsto (fun n => weightedError w (G n) F (u,v)) atTop (𝓝 0) :=
    hj.uniform.1.tendsto_at (u,v)
  have h₁ := (h₀.div_const (w u * w v)).add_const (F (u,v))
  have hn := (mul_pos (hw u) (hw v)).ne'
  rw [zero_div, zero_add] at h₁
  refine h₁.congr' (.of_forall fun n => ?_)
  change w u * w v * (G n u v - F (u,v)) / (w u * w v) + F (u,v) = G n u v
  rw [mul_div_cancel_left₀ _ hn, sub_add_cancel]

theorem heat_approximation (hh : 0 < h) (x : ℝ)
    (hf : ContDiff ℝ ∞ F) (hu : ∀ p, |F p| ≤ 1) (hb : BoundedDerivatives F) :
    ∃ G : ℕ → Kernel, (∀ n, SmoothSum (G n)) ∧ (∀ n u v, |G n u v| ≤ 1) ∧
      WeightedC2 (heat h x) F G := by
  obtain ⟨B,h₁,h₂⟩ := hb
  obtain ⟨A,hA⟩ := gaussian_control hh x
  obtain ⟨L,hL,hc⟩ := cut_uniform
  let K := max L (max B A)
  have hKL : L ≤ K := le_max_left _ _
  have hKB : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKA : A ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n) : ε n ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold ε; positivity, by unfold ε; rw [div_le_iff₀ (by positivity)]; simp⟩
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let w := MildKernel.φ h x 0
  have aux (n : ℕ) : ∃ R : ℝ, 1 ≤ R ∧ WeightControl w K R (ε n) ∧
      WeightControl (deriv w) K R (ε n) ∧ WeightControl (deriv (deriv w)) K R (ε n) :=
    ((eventually_ge_atTop (1:ℝ)).and (hA K hKA _ (he n).1)).exists
  have step (n : ℕ) : ∃ U : Kernel, SmoothSum U ∧ (∀ u v, |U u v| ≤ 1) ∧
      C2Error (9*err K (ε n)) (weightedError w U F) := by
    obtain ⟨R,hr,hw₀,hw₁,hw₂⟩ := aux n
    obtain ⟨hc₀,hc₁,hc₂⟩ := hc K hKL R hr
    exact weighted_window hr (hL.trans hKL) (he n) (MildKernel.smooth h x 0)
      hw₀ hw₁ hw₂ hc₀ hc₁ hc₂ hf hu
      (fun i p => (h₁ i p).trans hKB) (fun i j p => (h₂ i j p).trans hKB)
  choose U hs hunit herr using step
  rw [heat_eq]
  refine ⟨U,hs,hunit,fun n => 9*err K (ε n),?_,herr⟩
  have hc' : Continuous (fun t => 9*err K t) := by unfold err; fun_prop
  simpa [err, Function.comp_def] using (hc'.tendsto 0).comp ht

/-- Full paper statement. The two state quantifiers follow the choice of
the sequence. Neither the upper mass nor the size of an insertion is fixed. -/
theorem normalized_tensor_approximation (hh : 0 < h) (x : ℝ)
    (hf : ContDiff ℝ ∞ F) (hu : ∀ p, |F p| ≤ 1) (hb : BoundedDerivatives F) :
    ∃ G : ℕ → Kernel, Approximation (heat h x) F G := by
  obtain ⟨U,hs,hunit,hj⟩ := heat_approximation hh x hf hu hb
  refine ⟨U,hs,hunit,hj,hj.at_point (fun y => heatKernel_pos hh (x-y)),?_,?_⟩
  · intro μ _ hμ n
    exact at_state hh x (hs n) (hunit n) μ hμ
  · intro μ _ hμ b y hby n
    exact after_insertion hh x (hs n) (hunit n) μ hμ b y hby

/-- Also give the dominated limit functional, without restricting μ to a
density. It can be used at any fixed inserted state via inserted_finite. -/
theorem Approximation.pair_limit (ha : Approximation (heat h x) F G) (hh : 0 < h)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n => pairing (heat h x) (G n) μ) atTop
      (𝓝 (pairing (heat h x) (fun u v => F (u,v)) μ)) :=
  pairing_limit (G := fun u v => F (u,v)) (heat_int hh x μ) ha.sums ha.unit ha.pointwise

end Unified.NTA
