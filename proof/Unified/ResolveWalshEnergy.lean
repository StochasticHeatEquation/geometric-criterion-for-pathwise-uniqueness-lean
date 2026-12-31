import Unified.ResolveWalshGrid

/-! Pathwise energy on elementary grids, by freezing coefficients in the
finite-dimensional Gaussian covariance formula. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian.WalshExp
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) {n : ℕ} (G : ElementaryGrid n)
    (a : G.Data P F)

def freeze {s : ℝ≥0} (b : ElementarySlab P F s) (ω : Ω) : ElementarySlab P F s where
  count := b.count
  cell := b.cell
  coeff i _ := b.coeff i ω
  measurable _ := measurable_const
  squareIntegrable _ := memLp_const _

include W in
lemma energy_cost {s t : ℝ≥0} (hst : s ≤ t) (b : ElementarySlab P F s) (ω : Ω) :
    ((t:ℝ)-s) * (∫ x, b.spatial ω x * b.spatial ω x) = cost b t ω := by
  have he := (freeze b ω).crossEnergy (freeze b ω) W hst
  have h1 (η : Ω) : (freeze b ω).spatial η = b.spatial ω := rfl
  simp only [h1,integral_const,probReal_univ,one_smul] at he
  rw [← he]
  have hx := W.sum_secondMoment (rects b t) (fun i => b.coeff i ω)
  simp only [sq] at hx
  exact hx.2

def pathSq (H : ℝ × Ω × ℝ → ℝ) (ω : Ω) :=
  ∫ t : ℝ, ∫ x : ℝ, H (t,ω,x)^2

include W in
lemma budget_eq (ω : Ω) : budget G a ω = pathSq (G.productField a) ω := by
  let d := fun i => freeze (a i) ω
  have hs := (G.crossEnergy d d W).symm.trans (G.integral_pair_field d d W)
  have hu (i : Fin n) (η : Ω) : (d i).spatial η = (a i).spatial ω := rfl
  have hv (t : ℝ) (η : Ω) : G.field d t η = G.field a t ω := rfl
  simp only [hu,hv,integral_const,probReal_univ,one_smul] at hs
  unfold pathSq ElementaryGrid.productField
  simp only [sq]
  exact Eq.trans (Finset.sum_congr rfl fun i _ => (energy_cost W (G.ordered i) (a i) ω).symm) hs

abbrev full (P : Measure Ω) := (volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))

lemma sq_int {f : ℝ × Ω × ℝ → ℝ} (hf : MemLp f 2 (full P)) :
    Integrable (pathSq f) P :=
  ((measurePreserving_prodAssoc volume P volume).integrable_comp_of_integrable
    hf.integrable_sq).integral_prod_left.integral_prod_right

lemma diff_le {f g : ℝ × Ω × ℝ → ℝ}
    (hf : MemLp f 2 (full P)) (hg : MemLp g 2 (full P)) :
    (∫ ω, ‖(pathSq f - pathSq g) ω‖ ∂P)
    ≤ ‖hf.toLp _ - hg.toLp _‖ * ‖hf.toLp _ + hg.toLp _‖ := by
  let e := measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)
  have hF := e.integrable_comp_of_integrable hf.integrable_sq
  have hG := e.integrable_comp_of_integrable hg.integrable_sq
  have hi := (hF.sub hG).norm.integral_prod_left
  calc
    _ ≤ ∫ ω, ∫ t, ∫ x, ‖f (t,ω,x)^2 - g (t,ω,x)^2‖ ∂volume ∂volume ∂P := by
      refine integral_mono_ae ((sq_int hf).sub (sq_int hg)).norm hi.integral_prod_right ?_
      filter_upwards [hF.integral_prod_left.prod_left_ae,hG.integral_prod_left.prod_left_ae,
        hi.prod_left_ae,Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hF.prod_right_ae),
        Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
          hG.prod_right_ae)] with ω hw hw' hw'' hx hx'
      change Integrable (fun t => ∫ x, f (t,ω,x)^2) volume at hw
      change Integrable (fun t => ∫ x, g (t,ω,x)^2) volume at hw'
      rw [Pi.sub_apply,pathSq,pathSq,← integral_sub hw hw']
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hw.sub hw').norm hw'' ?_)
      filter_upwards [hx,hx'] with t ht ht'
      change Integrable (fun x => f (t,ω,x)^2) volume at ht
      change Integrable (fun x => g (t,ω,x)^2) volume at ht'
      rw [← integral_sub ht ht']
      exact norm_integral_le_integral_norm _
    _ = ∫ p, ‖f p ^ 2 - g p ^ 2‖ ∂full P := by
      refine (integral_prod_symm _ hi).symm.trans ((integral_prod _ (hF.sub hG).norm).symm.trans ?_)
      exact e.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding
        (fun p => ‖f p ^ 2 - g p ^ 2‖)
    _ ≤ _ := by
      have ha := (hf.sub hg).norm
      have hb := (hf.add hg).norm
      have hn := abs_real_inner_le_norm (ha.toLp _) (hb.toLp _)
      rw [← MemLp.toLp_sub,← MemLp.toLp_add,Lp.norm_toLp,Lp.norm_toLp]
      rw [L2.inner_def,Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm _ (hf.sub hg).aestronglyMeasurable,
        eLpNorm_norm _ (hf.add hg).aestronglyMeasurable] at hn
      refine le_trans ?_ ((le_abs_self _).trans hn)
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with p hp hp'
      rw [hp,hp']
      simp [sq_sub_sq]

lemma pathSq_limit {f : ℕ → ℝ × Ω × ℝ → ℝ} {g : ℝ × Ω × ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (full P)) (hg : MemLp g 2 (full P))
    (ht : Tendsto (fun n => (hf n).toLp _) atTop (𝓝 (hg.toLp _))) :
    TendstoInMeasure P (fun n => pathSq (f n)) atTop (pathSq g) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp ht).mul (ht.add_const (hg.toLp _)).norm
  rw [zero_mul] at h1
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) ?_
  intro n
  have hi := (sq_int (hf n)).sub (sq_int hg)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm hi.1,← ofReal_integral_norm_eq_lintegral_eNorm hi]
  exact ENNReal.ofReal_le_ofReal (diff_le (hf n) hg)

end Unified.Gaussian.WalshExp
#print axioms Unified.Gaussian.WalshExp.pathSq_limit
#print axioms Unified.Gaussian.WalshExp.budget_eq
