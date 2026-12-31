import Unified.DotTakeover.OrdinaryWindowIntegral

noncomputable section
open MeasureTheory Set Filter Finset SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowLR

/-- Uniform limsup, with the supremum over all finite nonnegative starts
inside the limsup (not merely a statement for a fixed sequence of starts).
At any fixed H and b the number of dyadic radii is finite. -/
theorem uniform_dyadic_limsup {H B : ℝ} (hH : 0 < H) (hH1 : H ≤ 1) (N : ℕ)
    (p : ℕ → FM → ℝ → ℝ≥0∞) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (prob : ∀ n μ x, p n μ x ≤ 1)
    (high : ∀ n μ x, x ∈ Icc (-2:ℝ) 2 → B < HeatStart.evolve μ H x → p n μ x ≤ ENNReal.ofReal A)
    (passing : ∀ (δ : ℝ), 0 < δ → ∀ j ≤ N, ∀ᶠ n in atTop,
      ∀ μ x, x ∈ first μ H B j → p n μ x ≤ ENNReal.ofReal (w j+δ+E)) :
    limsup (fun n => ⨆ μ : FM, ordinaryAverage (p n μ)) atTop ≤
      ENNReal.ofReal (4*(A+E)+20/(2:ℝ)^N+∑ j ∈ Finset.range (N+1), (40/(2:ℝ)^j)*w j) := by
  let C := 4*(A+E)+20/(2:ℝ)^N+∑ j ∈ Finset.range (N+1), (40/(2:ℝ)^j)*w j
  let S := ∑ j ∈ Finset.range (N+1), (40/(2:ℝ)^j)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (hw j)))
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => by positivity)
  apply (limsup_le_iff').mpr
  intro y hy
  by_cases hyT : y = ⊤
  · exact Eventually.of_forall fun n => by rw [hyT]; exact le_top
  have hy' : C < y.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hyT).mpr hy
    change (ENNReal.ofReal C).toReal < y.toReal at h
    simpa only [ENNReal.toReal_ofReal hC] using h
  let δ := (y.toReal-C)/(1+S)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hy') (by positivity)
  have hδS : δ*(1+S) = y.toReal-C := div_mul_cancel₀ _ (by positivity)
  have hfin : ∀ᶠ n in atTop, ∀ j : Fin (N+1), ∀ μ x, x ∈ first μ H B j.val →
      p n μ x ≤ ENNReal.ofReal (w j.val+δ+E) :=
    Filter.eventually_all.mpr (fun j => passing δ hδ j.val (Nat.le_of_lt_succ j.isLt))
  filter_upwards [hfin] with n hn
  apply iSup_le
  intro μ
  have h := finite_dyadic_integral μ hH hH1 N (p n μ) (fun j => w j+δ)
    (fun j => add_nonneg (hw j) hδ.le) hA hE (prob n μ) (high n μ)
    (fun j hj x hx => hn ⟨j,Nat.lt_succ_of_le hj⟩ μ x hx)
  have he : 4*(A+E)+20/(2:ℝ)^N+(∑ j ∈ Finset.range (N+1), (40/(2:ℝ)^j)*(w j+δ)) =
    C+δ*S := by
    dsimp [C,S]
    simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  rw [he] at h
  have hc : C+δ*S ≤ y.toReal := by linarith only [hδS,hδ.le]
  exact h.trans ((ENNReal.ofReal_le_ofReal hc).trans_eq (ENNReal.ofReal_toReal hyT))

end Unified.DotTakeover.OrdinaryWindowLR
#print axioms Unified.DotTakeover.OrdinaryWindowLR.uniform_dyadic_limsup
