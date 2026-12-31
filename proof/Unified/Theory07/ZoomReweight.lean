import Unified.Theory07.ZoomAtomic

open MeasureTheory Set Metric
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace Unified.Theory07
open Unified.Gaussian

private theorem one_window (ξ : FiniteMeasure ℝ) {d : ℝ} {ψ : ℝ → ℝ}
    (ht : IsTest ψ) (hp : 0 ≤ ψ) (hd : 0 < d) (h : 2*d ≤ pair ξ ψ) :
    ∃ ν : FiniteMeasure ℝ,
      (ν : Measure ℝ) = (ξ : Measure ℝ).withDensity
        (fun y => ENNReal.ofReal (d * ψ y / pair ξ ψ)) ∧
      (ν : Measure ℝ).real univ = d ∧
      ∀ᵐ y ∂(ν : Measure ℝ), y ∈ tsupport ψ := by
  have hq : 0 < pair ξ ψ := lt_of_lt_of_le (by positivity) h
  let g := fun y => d * ψ y / pair ξ ψ
  have hi : Integrable g (ξ : Measure ℝ) :=
    ((ht.1.continuous.integrable_of_hasCompactSupport ht.2).const_mul d).div_const _
  have hg : Measurable g := (measurable_const.mul ht.1.continuous.measurable).div_const _
  have hg' (y) : 0 ≤ g y := div_nonneg (mul_nonneg hd.le (hp y)) hq.le
  have he : (∫ y, g y ∂(ξ : Measure ℝ)) = d := by
    unfold g
    rw [integral_div,integral_const_mul]
    exact mul_div_cancel_right₀ _ hq.ne'
  let ρ := (ξ : Measure ℝ).withDensity (fun y => ENNReal.ofReal (g y))
  have hm : ρ univ = ENNReal.ofReal d := by
    unfold ρ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg'),he]
  have hf : IsFiniteMeasure ρ := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨⟨ρ,hf⟩,rfl,?_,?_⟩
  · change (ρ univ).toReal = d
    rw [hm,ENNReal.toReal_ofReal hd.le]
  · apply (ae_withDensity_iff hg.ennreal_ofReal).mpr
    exact ae_of_all _ fun y hy => subset_closure (show y ∈ Function.support ψ from
      fun e => hy (by simp [g,e]))

private theorem sum_windows {n : ℕ} (ξ : FiniteMeasure ℝ)
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, Measurable (w i)) (hn : ∀ i y, 0 ≤ w i y)
    (ν : Fin n → FiniteMeasure ℝ)
    (he : ∀ i, (ν i : Measure ℝ) = (ξ : Measure ℝ).withDensity
      (fun y => ENNReal.ofReal (w i y))) :
    (∑ i, (ν i : Measure ℝ)) = (ξ : Measure ℝ).withDensity
      (fun y => ENNReal.ofReal (∑ i, w i y)) ∧
    ∀ g : ℝ →ᵇ ℝ, Integrable (fun y => (∑ i, w i y) * g y) (ξ : Measure ℝ) ∧
      (∫ y, g y ∂(∑ i, (ν i : Measure ℝ))) =
        ∫ y, (∑ i, w i y) * g y ∂(ξ : Measure ℝ) := by
  have hs : (∑ i, (ν i : Measure ℝ)) = (ξ : Measure ℝ).withDensity
      (fun y => ENNReal.ofReal (∑ i, w i y)) := by
    ext s h
    rw [← Measure.sum_fintype,Measure.sum_apply _ h,tsum_fintype,withDensity_apply _ h]
    simp_rw [he,withDensity_apply _ h,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i _)]
    exact (lintegral_finsetSum _ (fun i _ => (hw i).ennreal_ofReal)).symm
  refine ⟨hs,fun g => ?_⟩
  have hi : Integrable g (∑ i, (ν i : Measure ℝ)) := g.integrable _
  have hm : Measurable (fun y => ENNReal.ofReal (∑ i, w i y)) :=
    (Finset.measurable_fun_sum _ (fun i _ => hw i)).ennreal_ofReal
  have hp (y) : 0 ≤ ∑ i, w i y := Finset.sum_nonneg fun i _ => hn i y
  rw [hs,integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [hs,integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩


/-- The atomic part of the final weight in the physical coordinates.
The windows and prescribed positive masses are fixed before the free state ξ.
No absolute continuity assumption on either state is needed. -/
theorem zoom_atomic_reweight {J : Type*} [Fintype J]
    (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0)
    (f : J → ℝ →ᵇ ℝ) (ε : J → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ (n : ℕ) (x d r : Fin n → ℝ) (ψ : Fin n → ℝ → ℝ),
      0 < n ∧ Function.Injective x ∧ (∀ i, 0 < d i) ∧
      (∑ i, d i) = (μ : Measure ℝ).real univ ∧ (∀ i, 0 < r i) ∧
      Pairwise (fun i k => Disjoint (ball (x i) (r i)) (ball (x k) (r k))) ∧
      Pairwise (fun i k => Disjoint (tsupport (ψ i)) (tsupport (ψ k))) ∧
      (∀ i, IsTest (ψ i) ∧ 0 ≤ ψ i ∧ ψ i ≠ 0 ∧ (∀ y, ψ i y ≤ 1) ∧
        ψ i (x i) = 1 ∧ tsupport (ψ i) ⊆ ball (x i) (r i)) ∧
      (∀ j, |(∑ i, d i * f j (x i)) - pair μ (f j)| < ε j / 4) ∧
      ∀ ξ : FiniteMeasure ℝ, (∀ i, 2*d i ≤ pair ξ (ψ i)) →
        let w := fun i y => d i * ψ i y / pair ξ (ψ i)
        ∃ ν : Fin n → FiniteMeasure ℝ,
          (∀ i, (ν i : Measure ℝ) = (ξ : Measure ℝ).withDensity
            (fun y => ENNReal.ofReal (w i y))) ∧
          (∀ i, (ν i : Measure ℝ).real univ = d i) ∧
          (∀ i, ∀ᵐ y ∂(ν i : Measure ℝ), y ∈ tsupport (ψ i)) ∧
          (∀ i, ∀ᵐ y ∂(ν i : Measure ℝ), y ∈ ball (x i) (r i)) ∧
          (∑ i, (ν i : Measure ℝ)) = (ξ : Measure ℝ).withDensity
            (fun y => ENNReal.ofReal (∑ i, w i y)) ∧
          (∀ g : ℝ →ᵇ ℝ, Integrable (fun y => (∑ i, w i y) * g y) (ξ : Measure ℝ) ∧
            (∫ y, g y ∂(∑ i, (ν i : Measure ℝ))) =
              ∫ y, (∑ i, w i y) * g y ∂(ξ : Measure ℝ)) ∧
          ∀ j, |(∫ y, f j y ∂(∑ i, (ν i : Measure ℝ))) - pair μ (f j)| < ε j / 2 ∧
            |(∫ y, (∑ i, w i y) * f j y ∂(ξ : Measure ℝ)) - pair μ (f j)| < ε j / 2 := by
  obtain ⟨n,x,d,r,ψ,hn,hx,hd,hs,hr,hb,ht,hψ,_,ha,replace⟩ :=
    zoom_atomic_approx μ hμ f ε hε
  refine ⟨n,x,d,r,ψ,hn,hx,hd,hs,hr,hb,ht,hψ,ha,?_⟩
  intro ξ hξ w
  choose ν he hm hu using fun i => one_window ξ (hψ i).1 (hψ i).2.1 (hd i) (hξ i)
  have hc (i) : ∀ᵐ y ∂(ν i : Measure ℝ), y ∈ ball (x i) (r i) :=
    (hu i).mono fun _ hy => (hψ i).2.2.2.2.2 hy
  have hw (i) : Measurable (w i) :=
    (measurable_const.mul (hψ i).1.1.continuous.measurable).div_const _
  have hp (i y) : 0 ≤ w i y :=
    div_nonneg (mul_nonneg (hd i).le ((hψ i).2.1 y))
      (le_trans (mul_nonneg (by norm_num) (hd i).le) (hξ i))
  obtain ⟨hν,hg⟩ := sum_windows ξ w hw hp ν he
  refine ⟨ν,he,hm,hu,hc,hν,hg,?_⟩
  intro j
  have h := (abs_sub_le _ _ _).trans_lt (add_lt_add (replace ν hm hc j) (ha j))
  rw [show ε j / 4 + ε j / 4 = ε j / 2 by ring] at h
  rw [← (hg (f j)).2]
  exact ⟨h,h⟩

#check one_window
#print axioms one_window
#check sum_windows
#print axioms sum_windows
#check zoom_atomic_reweight
#print axioms zoom_atomic_reweight

end Unified.Theory07
