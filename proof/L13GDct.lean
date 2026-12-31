import L13GLocate

/- Dominated convergence in the two different L² spaces is used below:
   once in space and once on the underlying probability space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.Innovations
open OrderChain.Rank (H act)
set_option maxHeartbeats 550000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]

lemma sqnorm (x : Lp E 2 P) : ‖x‖ ^ 2 = ∫ ω, ‖x ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma dominated (u : ℕ → Lp E 2 P) (x : Lp D 2 P) (C : ℝ)
    (hb : ∀ n, ∀ᵐ ω ∂P, ‖u n ω‖ ≤ C * ‖x ω‖)
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => u n ω) atTop (𝓝 0)) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  have hi (v : Lp E 2 P) : Integrable (fun ω => ‖v ω‖ ^ 2) P := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜:=ℝ) v v
  have hv : Integrable (fun ω => C ^ 2 * ‖x ω‖ ^ 2) P := by
    simpa only [real_inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜:=ℝ) x x).const_mul (C ^ 2)
  have ht : Tendsto (fun n => ∫ ω, ‖u n ω‖ ^ 2 ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence _ (fun n => (hi (u n)).aestronglyMeasurable) hv
    · intro n
      filter_upwards [hb n] with ω hw
      rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw _
    filter_upwards [hc] with ω hw
    simpa only [norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
      using hw.norm.pow 2
  rw [integral_zero] at ht
  simp_rw [← sqnorm] at ht
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto 0).comp ht

lemma multiplier_limit {B : ℕ → ℝ → ℝ} {b : ℝ → ℝ} {C : ℝ}
    (hm : ∀ n, Measurable (B n)) (hm' : Measurable b)
    (hb : ∀ n y, |B n y| ≤ C) (hb' : ∀ y, |b y| ≤ C)
    (hc : ∀ᵐ y ∂volume, Tendsto (fun n => B n y) atTop (𝓝 (b y))) (x : H) :
    Tendsto (fun n => ‖act (B n) x - act b x‖) atTop (𝓝 0) := by
  apply dominated _ x (C+C)
  · intro n
    filter_upwards [Lp.coeFn_sub (act (B n) x) (act b x),
      OrderChain.Rank.act_ae (hm n) (hb n) x,OrderChain.Rank.act_ae hm' hb' x] with y hy h h'
    rw [hy,Pi.sub_apply,h,h',← sub_mul,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb n y) (hb' y)))
      (norm_nonneg _)
  filter_upwards [ae_all_iff.mpr fun n => Lp.coeFn_sub (act (B n) x) (act b x),
    ae_all_iff.mpr fun n => OrderChain.Rank.act_ae (hm n) (hb n) x,OrderChain.Rank.act_ae hm' hb' x,hc]
    with y hy h h' ht
  have h₀ := (ht.mul_const (x y)).sub_const (b y * x y)
  rw [sub_self] at h₀
  exact h₀.congr' (Eventually.of_forall fun n => by dsimp only; rw [hy n,Pi.sub_apply,h n,h'])

end AnyRank.Innovations
#check AnyRank.Innovations.dominated
#print axioms AnyRank.Innovations.multiplier_limit
