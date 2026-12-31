import Unified.DotTakeover.G04Laplace.G04ForwardReadLimitR1
import Unified.DotTakeover.G04Laplace.G04HeatL1ZeroR4
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- True finite first-moment bound transfers to the integral pairing
against any integrable deterministic density, including differences
between heat-smoothed and unsmoothed dual densities. -/
theorem density_pair_joint_integrable (u : Ω × ℝ → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g) (hgn : ∀ x, 0 ≤ g x)
    {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal (u (ω,x)) ∂P) ≤ ENNReal.ofReal K) :
    Integrable (fun z : Ω × ℝ => u z*g z.2) (P.prod volume) ∧
    (∫ ω, ∫ x, u (ω,x)*g x ∂volume ∂P) ≤ K*(∫ x, g x) := by
  let f (z : Ω × ℝ) := u z*g z.2
  have hf : Measurable f := hu.mul (hg.comp measurable_snd)
  have hn (z : Ω × ℝ) : 0 ≤ f z := mul_nonneg (hun z) (hgn _)
  have hbound : (∫⁻ z, ENNReal.ofReal (f z) ∂P.prod volume) ≤
      ENNReal.ofReal (K*(∫ x, g x)) := by
    rw [lintegral_prod _ hf.ennreal_ofReal.aemeasurable,lintegral_lintegral_swap
      (f:=fun ω x => ENNReal.ofReal (f (ω,x))) hf.ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal K*ENNReal.ofReal (g x) := by
        apply lintegral_mono_ae
        filter_upwards [hm] with x hx
        have he : (∫⁻ ω, ENNReal.ofReal (f (ω,x)) ∂P) =
            ENNReal.ofReal (g x) * ∫⁻ ω, ENNReal.ofReal (u (ω,x)) ∂P := by
          have he' (ω : Ω) : ENNReal.ofReal (f (ω,x)) =
              ENNReal.ofReal (g x)*ENNReal.ofReal (u (ω,x)) := by
            change ENNReal.ofReal (u (ω,x)*g x) = _
            rw [mul_comm,ENNReal.ofReal_mul (hgn x)]
          simp_rw [he']
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        rw [he,mul_comm (ENNReal.ofReal K)]
        gcongr
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgn),
          ENNReal.ofReal_mul hK]
  have hi : Integrable f (P.prod volume) :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hn)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  refine ⟨hi,?_⟩
  rw [integral_integral hi]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (integral_nonneg hgn))).mp hbound

theorem exp_neg_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a)-Real.exp (-b)| ≤ |a-b| := by
  have hB (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : ‖-Real.exp (-x)‖ ≤ 1 := by
    rw [norm_neg,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hder (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
    simpa only [neg_mul,one_mul,mul_neg,mul_one] using (hasDerivAt_neg x).exp
  simpa only [Real.norm_eq_abs,one_mul] using (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x => Real.exp (-x)) (f':=fun x => -Real.exp (-x)) (fun x _ => (hder x).hasDerivWithinAt)
    hB hb ha

/-- Mean Laplace weight continuity when the actual dual density converges
in spatial L1 and the independent forward field has a uniform first
moment. No pointwise spatial boundedness of either field is needed. -/
theorem density_pair_weight_L1 (u : Ω × ℝ → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g) (hgn : ∀ x, 0 ≤ g x)
    (G : ℕ → ℝ → ℝ) (hG : ∀ n, Measurable (G n)) (hGi : ∀ n, Integrable (G n))
    (hGn : ∀ n x, 0 ≤ G n x) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal (u (ω,x)) ∂P) ≤ ENNReal.ofReal K)
    (hlim : Tendsto (fun n => ∫ x, |G n x-g x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |Real.exp (-(∫ x, u (ω,x)*G n x)) -
      Real.exp (-(∫ x, u (ω,x)*g x))| ∂P) atTop (𝓝 0) := by
  have hi := density_pair_joint_integrable u hu hun g hg hgi hgn hK hm
  have hI (n : ℕ) := density_pair_joint_integrable u hu hun (G n) (hG n) (hGi n) (hGn n) hK hm
  have hd (n : ℕ) := density_pair_joint_integrable u hu hun (fun x => |G n x-g x|)
    (continuous_abs.measurable.comp ((hG n).sub hg)) ((hGi n).sub hgi).abs (fun _ => abs_nonneg _) hK hm
  have hD (n : ℕ) : ∀ᵐ ω ∂P, Integrable (fun x => u (ω,x)*G n x) ∧
      Integrable (fun x => u (ω,x)*g x) ∧ Integrable (fun x => u (ω,x)*|G n x-g x|) := by
    filter_upwards [(hI n).1.prod_right_ae,hi.1.prod_right_ae,(hd n).1.prod_right_ae] with ω h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have hbound (n : ℕ) : (∫ ω, |Real.exp (-(∫ x, u (ω,x)*G n x)) -
      Real.exp (-(∫ x, u (ω,x)*g x))| ∂P) ≤ K*(∫ x, |G n x-g x|) := by
    have hdom : ∀ᵐ ω ∂P, |Real.exp (-(∫ x, u (ω,x)*G n x)) -
        Real.exp (-(∫ x, u (ω,x)*g x))| ≤ ∫ x, u (ω,x)*|G n x-g x| := by
      filter_upwards [hD n] with ω hω
      refine (exp_neg_lipschitz (integral_nonneg fun x => mul_nonneg (hun _) (hGn n x))
        (integral_nonneg fun x => mul_nonneg (hun _) (hgn x))).trans ?_
      rw [← integral_sub hω.1 hω.2.1]
      calc
        _ ≤ ∫ x, |u (ω,x)*G n x-u (ω,x)*g x| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun x => u (ω,x)*G n x-u (ω,x)*g x)
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ fun x => by
            change |u (ω,x)*G n x-u (ω,x)*g x| = u (ω,x)*|G n x-g x|
            rw [← mul_sub,abs_mul,abs_of_nonneg (hun _)]
    have hmeas : AEStronglyMeasurable (fun ω => |Real.exp (-(∫ x, u (ω,x)*G n x)) -
        Real.exp (-(∫ x, u (ω,x)*g x))|) P :=
      (continuous_abs.measurable.comp_aemeasurable
        ((Real.continuous_exp.measurable.comp_aemeasurable ((hI n).1.integral_prod_left.aemeasurable.neg)).sub
          (Real.continuous_exp.measurable.comp_aemeasurable (hi.1.integral_prod_left.aemeasurable.neg)))).aestronglyMeasurable
    have hif : Integrable (fun ω => |Real.exp (-(∫ x, u (ω,x)*G n x)) -
        Real.exp (-(∫ x, u (ω,x)*g x))|) P := by
      apply ((hd n).1.integral_prod_left).mono' hmeas
      filter_upwards [hdom] with ω hω
      simpa only [Real.norm_eq_abs,abs_abs] using hω
    exact (integral_mono_ae hif (hd n).1.integral_prod_left hdom).trans (hd n).2
  have ht : Tendsto (fun n => K*(∫ x, |G n x-g x|)) atTop (𝓝 0) := by simpa only [mul_zero] using hlim.const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg fun ω => abs_nonneg _) hbound

end G04.Dual.Grid
#print axioms G04.Dual.Grid.density_pair_joint_integrable
#print axioms G04.Dual.Grid.exp_neg_lipschitz
#print axioms G04.Dual.Grid.density_pair_weight_L1
