import Unified.Theory09.StableResidual
import Unified.Theory09.Raw

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

def avg (v f : ℝ → ℝ) := (∫ y, v y * f y) / (∫ y, v y)

theorem avg_le {v f : ℝ → ℝ} (hv : ∀ y, 0 ≤ v y) (hf : ∀ y, |f y| ≤ 1) : |avg v f| ≤ 1 := by
  unfold avg
  by_cases h : 0 < ∫ y, v y
  · have hi := Integrable.of_integral_ne_zero h.ne'
    rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hv y)]
    exact mul_le_of_le_one_right (hv y) (hf y)
  · simp [(le_antisymm (le_of_not_gt h) (integral_nonneg hv))]

theorem measurable_avg {S : Type*} [MeasurableSpace S] {v f : S → ℝ → ℝ}
    (hv : Measurable (Function.uncurry v)) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun s => avg (v s) (f s)) :=
  ((hv.mul hf).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div
    (hv.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- A(z) includes the leading mass factor. b is the weighted mass of
the incoming atom. At zero mass the updated pair consists of the atom alone. -/
def insertion (A : ℝ → ℝ) (z b C D E : ℝ) : ℝ :=
  if z = 0 then A b * E else A (z+b) * mix C D E (b/z) - A z*C

theorem insertion_le {A : ℝ → ℝ} {M z b C D E : ℝ} (hm : 0 ≤ M)
    (hA : ∀ x, 0 ≤ x → |A x| ≤ M*x)
    (hd : ∀ x r, 0 ≤ x → 0 ≤ r → |A (x+r) - A x| ≤ M*r)
    (hz : 0 ≤ z) (hb : 0 ≤ b) (hc : |C| ≤ 1) (hD : |D| ≤ 1) (he : |E| ≤ 1) :
    |insertion A z b C D E| ≤ 5*M*b := by
  unfold insertion
  split_ifs with h
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans ((hA b hb).trans
      (mul_le_mul_of_nonneg_right (by linarith) hb))
  · have h₁ : |A (z+b) - A z| ≤ M*z*(b/z) := by
      rw [mul_assoc,mul_div_cancel₀ _ h]
      exact hd z b hz hb
    refine (raw_change hc hD he (div_nonneg hb hz) (hA z hz) h₁).trans_eq ?_
    field_simp

def pairIncrement (A : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (y b : ℝ) : ℝ :=
  insertion A (∫ s, v s) b
    (avg v (fun s => avg v (K s))) (avg v (fun s => (K s y + K y s)/2)) (K y y)

theorem pairIncrement_le {A : ℝ → ℝ} {M : ℝ} {K : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hm : 0 ≤ M) (hA : ∀ x, 0 ≤ x → |A x| ≤ M*x)
    (hd : ∀ x r, 0 ≤ x → 0 ≤ r → |A (x+r) - A x| ≤ M*r)
    (hk : ∀ x y, |K x y| ≤ 1) (hv : ∀ y, 0 ≤ v y) (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    |pairIncrement A K v y b| ≤ 5*M*b := by
  refine insertion_le hm hA hd (integral_nonneg hv) hb
    (avg_le hv fun s => avg_le hv (hk s)) (avg_le hv fun s => ?_) (hk y y)
  have h₁ := abs_le.mp (hk s y)
  have h₂ := abs_le.mp (hk y s)
  rw [abs_le]
  constructor <;> linarith

theorem measurable_increment {S : Type*} [MeasurableSpace S] {v : S → ℝ → ℝ}
    {y b : S → ℝ} {A : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hA : Measurable A) (hk : Measurable (Function.uncurry K))
    (hv : Measurable (Function.uncurry v)) (hy : Measurable y) (hb : Measurable b) :
    Measurable (fun s => pairIncrement A K (v s) (y s) (b s)) := by
  have hz : Measurable (fun s => ∫ t, v s t) :=
    (hv.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hC : Measurable (fun s => avg (v s) (fun r => avg (v s) (K r))) := by
    apply measurable_avg hv
    exact measurable_avg (v := fun p : S × ℝ => v p.1) (f := fun p => K p.2)
      (hv.comp (measurable_fst.fst.prodMk measurable_snd))
      (hk.comp (measurable_fst.snd.prodMk measurable_snd))
  have hD : Measurable (fun s => avg (v s) (fun r => (K r (y s) + K (y s) r)/2)) := by
    apply measurable_avg hv
    exact ((hk.comp (measurable_snd.prodMk (hy.comp measurable_fst))).add
      (hk.comp ((hy.comp measurable_fst).prodMk measurable_snd))).div_const _
  have hE : Measurable (fun s => K (y s) (y s)) := hk.comp (hy.prodMk hy)
  unfold pairIncrement insertion mix
  have hr := hb.div hz
  have hm := ((hC.add (((measurable_const (a := (2:ℝ))).mul hr).mul hD)).add
    ((hr.pow_const 2).mul hE)).div (((measurable_const (a := (1:ℝ))).add hr).pow_const 2)
  exact Measurable.ite (hz (measurableSet_singleton 0)) ((hA.comp hb).mul hE)
    (((hA.comp (hz.add hb)).mul hm).sub ((hA.comp hz).mul hC))

end Unified.Theory09
