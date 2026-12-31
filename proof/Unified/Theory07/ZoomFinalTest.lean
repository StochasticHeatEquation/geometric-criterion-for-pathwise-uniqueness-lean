import Unified.Theory07.ZoomReweight
import Unified.Theory01.ZoomBackground
import Unified.Local16.ZoomFinalLaw

open MeasureTheory Set Filter Topology SheTheorem
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace Unified.Theory07
open Gaussian Theory01 Theory01.Background Local16.Control

private theorem bounded_physical {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : ZoomPhysical b f) :
    ∃ g : ℝ →ᵇ ℝ, ⇑g = f := by
  rcases hf with ht | ⟨c,rfl⟩
  · exact ⟨⟨⟨f,ht.1.continuous⟩,Metric.isBounded_range_iff.1
      (ht.2.isCompact_range ht.1.continuous).isBounded⟩,rfl⟩
  have ht : 0 < 128*b := by positivity
  let p := BoundedContinuousFunction.mkOfBound
    (⟨heatKernel (128*b),continuous_heatKernel ht⟩ : C(ℝ,ℝ))
    (heatKernel (128*b) 0) (by
      intro x y
      change dist (heatKernel (128*b) x) (heatKernel (128*b) y) ≤ _
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [heatKernel_nonneg (128*b) x,heatKernel_nonneg (128*b) y,
        heatKernel_le_at_zero ht x,heatKernel_le_at_zero ht y])
  exact ⟨c • p,rfl⟩

/-- Combine the signed readings on the same free state. -/
private theorem fixed_reading {R η : ℝ} {χ : ℝ → ℝ}
    (he : η ∈ Ioo (0:ℝ) 1) (hc : Cut R χ)
    {ξ μ : FiniteMeasure ℝ} {A w f : ℝ → ℝ}
    (hexp : ∀ x, Real.exp (A x) = 1 - (1-η)*χ x + w x)
    (hi : Integrable f (residual ξ he hc).toMeasure)
    (hw : Integrable (fun x => w x * f x) ξ.toMeasure)
    {e : ℝ} (hbg : |pair (residual ξ he hc) f| < e / 4)
    (hat : |pair ξ (fun x => w x * f x) - pair μ f| < e / 2) :
    Integrable (fun x => Real.exp (A x) * f x) ξ.toMeasure ∧
      |pair ξ (fun x => Real.exp (A x) * f x) - pair μ f| < 3*e/4 := by
  have hm : Measurable (weight η χ) :=
    measurable_const.sub (measurable_const.mul hc.meas)
  have hn (x) : 0 ≤ weight η χ x := he.1.le.trans (weight_bounds he hc x).1
  have ht : ∀ᵐ x ∂ξ.toMeasure, ENNReal.ofReal (weight η χ x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hb := (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal ht (g := f)).mp hi
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _)] at hb
  have eq : pair (residual ξ he hc) f = ∫ x, weight η χ x * f x ∂ξ.toMeasure := by
    change (∫ x, f x ∂ξ.toMeasure.withDensity (fun x => ENNReal.ofReal (weight η χ x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal ht]
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _)]
  have hfun : (fun x => Real.exp (A x) * f x) =
      fun x => weight η χ x * f x + w x * f x :=
    funext fun x => by rw [hexp,add_mul]; rfl
  rw [hfun]
  refine ⟨hb.add hw,?_⟩
  change |(∫ x, weight η χ x * f x + w x * f x ∂ξ.toMeasure) - pair μ f| < _
  rw [integral_add hb hw,← eq,add_sub_assoc]
  refine (abs_add_le _ _).trans_lt ((add_lt_add hbg hat).trans_eq ?_)
  ring

/-- Physical tests in the last segment of zoom access. The tolerance and
windows precede the heat budget. The cutoff and floor precede the free state.
No choice of a probability law is made here. -/
theorem zoom_final_test_error {m : ℕ} {b : ℝ} (hb : 0 < b) (hu : b < 1/16)
    (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0)
    (f : Fin m → ℝ → ℝ) (hf : ∀ j, ZoomPhysical b (f j))
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ τ : ℝ, 0 < τ ∧ (∀ j, τ < ε j / 4) ∧
    ∃ (n : ℕ) (ψ : Fin n → ℝ → ℝ) (d : Fin n → ℝ),
      0 < n ∧ (∀ i, Bright (ψ i)) ∧ (∀ i x, ψ i x ∈ Icc (0:ℝ) 1) ∧
      (∀ i, 0 < d i) ∧ (∑ i, d i) = μ.toMeasure.real univ ∧
      Pairwise (fun i k => Disjoint (tsupport (ψ i)) (tsupport (ψ k))) ∧
      ∀ M₂ : ℝ, 0 < M₂ →
      ∃ (R η : ℝ) (χ : ℝ → ℝ), 0 < R ∧ η ∈ Ioo (0:ℝ) 1 ∧ IsTest χ ∧
        Cut R χ ∧ (∀ x, 2*R ≤ |x| → χ x = 0) ∧
        ∀ ξ ∈ freeTarget ψ d M₂,
          let A := zoomFinalA η χ ψ d ξ
          (∀ j, Integrable (fun x => Real.exp (A x) * f j x) ξ.toMeasure ∧
            |pair ξ (fun x => Real.exp (A x) * f j x) - pair μ (f j)| < 3 * ε j / 4) ∧
          zoomFinalEvent A ξ f τ ⊆ {ν | ∀ j, |pair ν (f j) - pair μ (f j)| < ε j} := by
  classical
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, t < ε j / 4 :=
    eventually_all.mpr fun j => Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (gt_mem_nhds (div_pos (hε j) (by norm_num)))
  obtain ⟨τ,hτ,ht⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and small).exists
  choose g hg using fun j => bounded_physical hb (hf j)
  have hfg : f = fun j => ⇑(g j) := funext fun j => (hg j).symm
  subst f
  obtain ⟨n,_,d,_,ψ,hn,_,hd,hs,_,_,hts,hψ,_,hat⟩ :=
    zoom_atomic_reweight μ hμ g ε hε
  have hp (i) : Bright (ψ i) := ⟨(hψ i).1,(hψ i).2.1,(hψ i).2.2.1⟩
  have hr (i x) : ψ i x ∈ Icc (0:ℝ) 1 := ⟨(hp i).nonneg x,(hψ i).2.2.2.1 x⟩
  refine ⟨τ,hτ,ht,n,ψ,d,hn,hp,hr,hd,hs,hts,?_⟩
  intro M₂ hm
  obtain ⟨R,hR,η,he,hbg⟩ := zoom_background_small hb hu hm _ hf ε hε
  obtain ⟨χ,hχ,hc,ho⟩ := smooth_cut R hR
  obtain ⟨_,_,_,_,_,_,hlog⟩ :=
    zoom_final_log_control he hχ hc.range (fun i => (hp i).test) hr
  refine ⟨R,η,χ,hR,he,hχ,hc,ho,?_⟩
  intro ξ hξ A
  obtain ⟨_,_,_,_,_,_,hi,ha⟩ := hat ξ hξ.1
  have hx := (hlog d hd ξ hξ.1).2.1
  have hread (j : Fin m) := fixed_reading (μ := μ) (ξ := ξ) (A := A) (f := ⇑(g j))
    (w := fun y => ∑ i, d i * ψ i y / pair ξ (ψ i)) he hc hx
    (hbg χ hc ξ hξ.2 j).1 (hi (g j)).1 (hbg χ hc ξ hξ.2 j).2.2 (ha j).2
  refine ⟨hread,?_⟩
  intro ν hν j
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hν j) (hread j).2).trans
    (by linarith [ht j]))

#check bounded_physical
#print axioms bounded_physical
#check fixed_reading
#print axioms fixed_reading
#check zoom_final_test_error
#print axioms zoom_final_test_error

end Unified.Theory07
