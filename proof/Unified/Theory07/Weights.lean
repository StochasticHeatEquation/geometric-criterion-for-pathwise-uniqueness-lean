import Unified.Theory07.Support

open Real MeasureTheory Filter
noncomputable section
namespace Unified.Theory07
variable {n : ℝ → ℝ} {β p q τ a φ : ℝ}

def gauss (x : ℝ) := exp (-(x^2)/2)
def phiZero := 1 / √(2*π)
def zeta (φ β : ℝ) (n : ℝ → ℝ) (x : ℝ) := gauss x ^ (1-β) * (n x/φ)^β

theorem phiZero_pos : 0 < phiZero := by unfold phiZero; positivity

theorem gauss_bounds (x : ℝ) : 0 < gauss x ∧ gauss x ≤ 1 :=
  ⟨exp_pos _, exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])⟩

theorem gauss_meas : AEStronglyMeasurable gauss volume := by
  have hc : Continuous gauss := by unfold gauss; fun_prop
  exact hc.aestronglyMeasurable

theorem zeta_zero (φ : ℝ) (n : ℝ → ℝ) : zeta φ 0 n = gauss := by
  ext x
  simp [zeta]

theorem zeta_bound {x : ℝ} (hf : 0 < φ) (hn : 0 ≤ n x) (hβ : 0 ≤ β) (hp : β ≤ 1/2) :
    0 ≤ zeta φ β n x ∧ zeta φ β n x ≤ 1+n x/φ ∧ (zeta φ β n x)^2 ≤ 1+n x/φ := by
  have h0 := div_nonneg hn hf.le
  have hg := rpow_le_one (gauss_bounds x).1.le (gauss_bounds x).2
    (show 0 ≤ 1-β by linarith)
  have hz : 0 ≤ zeta φ β n x := mul_nonneg (rpow_nonneg (gauss_bounds x).1.le _) (rpow_nonneg h0 _)
  have hu : zeta φ β n x ≤ (n x/φ)^β := mul_le_of_le_one_left (rpow_nonneg h0 _) hg
  have hb (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : (n x/φ)^t ≤ 1+n x/φ := by
    rcases le_total (n x/φ) 1 with h|h
    · exact (rpow_le_one h0 h ht).trans (le_add_of_nonneg_right h0)
    simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le h ht').trans
      (show (n x/φ)^(1:ℝ) ≤ 1+n x/φ by rw [rpow_one]; linarith)
  refine ⟨hz,hu.trans (hb β hβ (by linarith)),(pow_le_pow_left₀ hz hu 2).trans ?_⟩
  rw [← rpow_mul_natCast h0]
  apply hb <;> norm_num <;> linarith

theorem zeta_moments (hf : 0 < φ) (hn : Density n) (hβ : 0 ≤ β) (hp : β ≤ 1/2) :
    Moments n (zeta φ β n) := by
  have hm : AEMeasurable (zeta φ β n) volume :=
    (gauss_meas.aemeasurable.pow_const (1-β)).mul
      ((hn.integrable.aemeasurable.div_const φ).pow_const β)
  have hi := hn.integrable.add (hn.square.div_const φ)
  have aux (v : ℝ → ℝ) (hv : AEMeasurable v volume)
      (hb : ∀ x, 0 ≤ n x → 0 ≤ v x ∧ v x ≤ 1+n x/φ) :
      Integrable (fun x => n x * v x) := by
    refine hi.mono' (hn.integrable.aemeasurable.mul hv).aestronglyMeasurable ?_
    filter_upwards [hn.nonneg] with x hx
    change ‖n x*v x‖ ≤ n x + n x*n x/φ
    rw [norm_eq_abs,abs_of_nonneg (mul_nonneg hx (hb x hx).1)]
    exact (mul_le_mul_of_nonneg_left (hb x hx).2 hx).trans_eq (by ring)
  refine ⟨hn,hm.aestronglyMeasurable,hn.nonneg.mono fun _ hx => (zeta_bound hf hx hβ hp).1,
    aux _ hm (fun _ hx => ⟨(zeta_bound hf hx hβ hp).1,(zeta_bound hf hx hβ hp).2.1⟩),
    aux _ (hm.pow_const (2:ℕ)) (fun _ hx => ⟨sq_nonneg _,(zeta_bound hf hx hβ hp).2.2⟩)⟩

/-- Substitute the actual density in the second Young inequality. -/
theorem power_point {x : ℝ} (hf : 0 < φ) (hn : 0 ≤ n x) (ht : 0 < τ)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hqb : q ≤ β) (hbp : β ≤ p) (hp : p ≤ 1/2) :
    φ*(a*(zeta φ β n x * (loss τ (zeta φ β n x))^β) - gauss x*Lzero a q p) ≤
      n x * loss τ (zeta φ β n x) := by
  let P := loss τ (zeta φ β n x)
  have hP : 0 ≤ P := (loss_range ht (zeta_bound hf hn (hq.trans hqb) (hbp.trans hp)).1).1
  have hg := (gauss_bounds x).1
  have hr := div_nonneg hn hf.le
  have hy := power_envelope ha hq hqb hbp hp
    (div_nonneg (mul_nonneg hr hP) hg.le)
  have eq : zeta φ β n x * P^β = gauss x * ((n x/φ*P)/gauss x)^β := by
    rw [zeta, rpow_sub hg, rpow_one, div_rpow (mul_nonneg hr hP) hg.le, mul_rpow hr hP]
    ring
  change φ*(a*(zeta φ β n x * P^β)-gauss x*Lzero a q p) ≤ n x*P
  rw [eq]
  have hh := mul_le_mul_of_nonneg_left hy (mul_pos hf hg).le
  have he : φ*gauss x*((n x/φ*P)/gauss x) = n x*P := by field_simp
  linarith

#print axioms phiZero_pos
#print axioms gauss_bounds
#print axioms gauss_meas
#print axioms zeta_zero
#print axioms zeta_bound
#print axioms zeta_moments
#print axioms power_point
#check power_point
end Unified.Theory07
