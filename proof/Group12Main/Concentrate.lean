import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace SHEUnified.Group12.Slice

/-- Arbitrary indices i are permitted after the input pair is chosen. -/
theorem common_limit {X E I : Type*} [MetricSpace X] [CompactSpace X]
    (embed : E → X) (F : E → I → ℝ) {ε : ℝ} (_he : 0 < ε)
    (h : ∀ a : X, ∃ G : I → ℝ, ∀ w : ℕ → E, Tendsto (embed ∘ w) atTop (𝓝 a) →
      ∀ᶠ n in atTop, ∀ i, |F (w n) i - G i| ≤ ε/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y, dist (embed x) (embed y) < η →
      ∀ i, |F x i - F y i| ≤ ε := by
  by_contra! bad
  obtain ⟨u,_,up,tu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose x y d i fail using fun n => bad (u n) (up n)
  obtain ⟨a,φ,mono,t⟩ := CompactSpace.tendsto_subseq (embed ∘ x)
  have ty : Tendsto (embed ∘ (y ∘ φ)) atTop (𝓝 a) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => dist_nonneg) ?_ (show Tendsto
        (fun n => u (φ n) + dist (embed (x (φ n))) a) atTop (𝓝 0) from ?_))
    · exact .of_forall fun n => (dist_triangle _ (embed (x (φ n))) _).trans
        (add_le_add (by rw [dist_comm]; exact (d (φ n)).le) le_rfl)
    simpa only [Function.comp_def,add_zero] using
      (tu.comp mono.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp t)
  obtain ⟨G,g⟩ := h a
  obtain ⟨n,hx,hy⟩ := ((g (x ∘ φ) t).and (g (y ∘ φ) ty)).exists
  have r := abs_sub_le (F (x (φ n)) (i (φ n))) (G (i (φ n))) (F (y (φ n)) (i (φ n)))
  apply (fail (φ n)).not_ge
  rw [abs_sub_comm (G _)] at r
  exact r.trans ((add_le_add (hx _) (hy _)).trans_eq (add_halves _))

theorem small_price {ε : ℝ} (he : 0 < ε) (A B H : ℝ) :
    ∃ d : ℝ, 0 < d ∧ 2*A*(B+1+1) * (H ^ (1/2:ℝ) * d ^ (1/8:ℝ)) ≤ ε := by
  have t : Tendsto (fun x : ℝ => 2*A*(B+1+1) * (H^(1/2:ℝ) * x^(1/8:ℝ)))
      (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1/8:ℝ) ≠ 0)] using
      (((tendsto_id (x := 𝓝 (0:ℝ))).rpow_const (p := 1/8) (.inr (by norm_num))).const_mul
        (H^(1/2:ℝ))).const_mul (2*A*(B+1+1))
  exact ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((t.eventually (ge_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The gap need not be uniformly integrable. Only its truncation at
    one is averaged. No moment above order one is assumed. -/
theorem small_average {D H : ℕ → Ω → ℝ} {B : ℝ} (hp : 0 ≤ B)
    (im : ∀ n, Measurable (D n)) (nn : ∀ n ω, 0 ≤ D n ω)
    (hi : ∀ n, Integrable (H n) P) (hm : ∀ n, (∫ ω, H n ω ∂P) ≤ B)
    (ap : ∀ δ : ℝ, 0 < δ → ∃ r : ℕ → Ω → ℝ,
      (∀ n ω, D n ω ≤ r n ω + δ * H n ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => r n ω) atTop (𝓝 0))
    (hn : ∀ n ω, 0 ≤ H n ω) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (∫ ω, min 1 (D n ω) ∂P) ≤ ε := by
  let δ := (ε/2)/(B+1)
  have pd : 0 < δ := by unfold δ; positivity
  have cost : δ*B ≤ ε/2 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one : B ≤ B+1) pd.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : B+1 ≠ 0))
  obtain ⟨r,bd,lim⟩ := ap δ pd
  let f (n : ℕ) (ω : Ω) := max 0 (min 1 (D n ω) - δ*H n ω)
  have mi (n) : Integrable (fun ω => min 1 (D n ω)) P := by
    refine (integrable_const (1:ℝ)).mono' (measurable_const.min (im n)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_min zero_le_one (nn n ω))]
    exact min_le_left _ _
  have fi (n) : Integrable (f n) P := by
    have fm := ((mi n).sub ((hi n).const_mul δ)).aemeasurable
    refine (integrable_const (1:ℝ)).mono' (aemeasurable_const.max fm).aestronglyMeasurable ?_
    filter_upwards with ω
    change ‖f n ω‖ ≤ 1
    rw [Real.norm_of_nonneg (le_max_left _ _ : 0 ≤ f n ω)]
    exact max_le zero_le_one ((sub_le_self _ (mul_nonneg pd.le (hn n ω))).trans
      (min_le_left _ _))
  have tf : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (fi n).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with ω
      rw [Real.norm_of_nonneg (le_max_left _ _ : 0 ≤ f n ω)]
      exact max_le zero_le_one ((sub_le_self _ (mul_nonneg pd.le (hn n ω))).trans
        (min_le_left _ _))
    filter_upwards [lim] with ω hω
    refine squeeze_zero' (.of_forall fun n => le_max_left _ _) ?_ (show Tendsto
      (fun n => max 0 (r n ω)) atTop (𝓝 0) by simpa using (tendsto_const_nhds (x := (0:ℝ))).max hω)
    exact .of_forall fun n => max_le_max le_rfl (sub_le_iff_le_add.mpr
      ((min_le_right _ _).trans (bd n ω)))
  filter_upwards [tf.eventually (ge_mem_nhds (half_pos he))] with n small
  have s : (∫ ω, min 1 (D n ω) ∂P) ≤ ∫ ω, f n ω + δ * H n ω ∂P := integral_mono (mi n)
    ((fi n).add ((hi n).const_mul δ)) (fun ω => sub_le_iff_le_add.mp (le_max_right 0 _))
  rw [integral_add (fi n) ((hi n).const_mul δ),integral_const_mul] at s
  exact s.trans ((add_le_add small ((mul_le_mul_of_nonneg_left (hm n) pd.le).trans cost)).trans_eq
    (add_halves _))

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.common_limit
#print axioms SHEUnified.Group12.Slice.common_limit
#check SHEUnified.Group12.Slice.small_price
#print axioms SHEUnified.Group12.Slice.small_price
#check SHEUnified.Group12.Slice.small_average
#print axioms SHEUnified.Group12.Slice.small_average
