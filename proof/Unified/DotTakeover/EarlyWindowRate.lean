import Unified.DotTakeover.EarlyWindowArithmetic

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow

def cap (C u σ : ℝ) (N j : ℕ) := if j ≤ N then C*(u/dyad j)^σ else 1

theorem cap_pos {C u σ : ℝ} (hC : 1 ≤ C) (hu : 0 < u) (N j : ℕ) :
    0 < cap C u σ N j := by
  unfold cap
  split
  · exact mul_pos (zero_lt_one.trans_le hC) (Real.rpow_pos_of_pos (div_pos hu (dyad_pos _)) _)
  · norm_num

theorem source_coefficient {u σ ζ C B : ℝ} (hu : 0 < u) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hC : 1 ≤ C) (hB : 0 ≤ B) {N j : ℕ} (hj : j ≤ N) (hN : dyad N < 2*u) :
    cap C u σ N (j+1)/(dyad j)^ζ*B*(scale N j-scale N (j+1)) ≤
      C*2^σ*B*u^σ*(dyad j)^(1-σ-ζ) := by
  have hw := dyad_pos j
  have hδ : 0 < (dyad j)^ζ := by positivity
  have hcap := next_window_bound hu hσ hC hj hN
  have hcap' : cap C u σ N (j+1) ≤ C*2^σ*(u/dyad j)^σ := hcap
  have he : scale N j-scale N (j+1) ≤ dyad j := by
    rw [scale,if_pos hj]
    exact sub_le_self _ (by unfold scale; split; exact (dyad_pos _).le; exact le_rfl)
  have hd : 0 ≤ scale N j-scale N (j+1) := sub_nonneg.mpr (scale_next_lt hj).le
  calc
    _ ≤ (C*2^σ*(u/dyad j)^σ)/(dyad j)^ζ*B*(dyad j) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcap' hδ.le) hB)
        he hd (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) _)) (Real.rpow_nonneg (div_nonneg hu.le hw.le) _)) hδ.le) hB)
    _ = _ := by
      rw [Real.div_rpow hu.le hw.le]
      rw [show C * 2 ^ σ * (u ^ σ / dyad j ^ σ) / dyad j ^ ζ * B * dyad j =
        C*2^σ*B*u^σ*(dyad j/(dyad j)^σ/(dyad j)^ζ) by ring]
      have he : dyad j/(dyad j)^σ/(dyad j)^ζ = (dyad j)^(1-σ-ζ) := by
        calc _ = (dyad j)^(1:ℝ)/(dyad j)^σ/(dyad j)^ζ := by rw [Real.rpow_one]
             _ = _ := by rw [← Real.rpow_sub hw,← Real.rpow_sub hw]
      rw [he]

theorem early_iterate_rate {σ ζ C : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ)
    (hβ : 0 < 1-σ-ζ) (hC : 1 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u B : ℝ) (N : ℕ) (I : ℕ → ℝ), 0 < u → 0 ≤ B →
      (∀ j ≤ N+1, 0 ≤ I j) →
      I 0 ≤ C*2^σ*u^σ →
      (∀ j ≤ N, I (j+1) ≤ (1+(dyad j)^ζ)*I j+
        C*2^σ*B*u^σ*(dyad j)^(1-σ-ζ)) →
      I (N+1) ≤ M*(1+B)*u^σ := by
  let α := 1/(1-(1/2:ℝ)^ζ)
  let β := 1/(1-(1/2:ℝ)^(1-σ-ζ))
  have ha : 0 ≤ α := by dsimp [α]; exact div_nonneg (by norm_num) (sub_nonneg.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hζ).le)
  have hb : 0 ≤ β := by dsimp [β]; exact div_nonneg (by norm_num) (sub_nonneg.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ).le)
  let M := Real.exp α * (C*2^σ)*(1+β)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro u B N I hu hB hI hI0 step
  let δ := fun j => (dyad j)^ζ
  let e := fun j => C*2^σ*B*u^σ*(dyad j)^(1-σ-ζ)
  have he j : 0 ≤ e j := by dsimp [e]; positivity [dyad_pos j]
  have hd j : 0 ≤ δ j := Real.rpow_nonneg (dyad_pos j).le _
  have h1 := finite_iteration I δ e (N:=N+1) hI (fun j _ => hd j) (fun j _ => he j)
    (fun j hj => step j (Nat.le_of_lt_succ hj))
  have hδ : (∑ j ∈ Finset.range (N+1), δ j) ≤ α := geometric_dyad hζ _
  have he' : (∑ j ∈ Finset.range (N+1), e j) ≤ C*2^σ*B*u^σ*β := by
    simp only [e,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric_dyad hβ _) (by positivity)
  have hsum : I 0+∑ j ∈ Finset.range (N+1), e j ≤ C*2^σ*u^σ+C*2^σ*B*u^σ*β := add_le_add hI0 he'
  have hlo : 0 ≤ I 0+∑ j ∈ Finset.range (N+1), e j :=
    add_nonneg (hI 0 (Nat.zero_le _)) (Finset.sum_nonneg (fun j _ => he j))
  calc
    _ ≤ Real.exp α*(C*2^σ*u^σ+C*2^σ*B*u^σ*β) :=
      h1.trans (mul_le_mul (Real.exp_le_exp.mpr hδ) hsum hlo (Real.exp_nonneg _))
    _ ≤ _ := by
      dsimp [M]
      have h := mul_nonneg (Real.exp_nonneg α) (mul_nonneg (mul_nonneg hC0 (by positivity : 0 ≤ (2:ℝ)^σ))
        (mul_nonneg (Real.rpow_nonneg hu.le σ) (add_nonneg hB hb)))
      nlinarith only [h]

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.source_coefficient
#print axioms Unified.DotTakeover.EarlyWindow.early_iterate_rate
