import Unified.Theory07.Perturb
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Real
noncomputable section
namespace CertMoments
open Unified.Theory07

variable {n z : ℝ → ℝ} {β : ℝ}

theorem jensen_sq (hz : Moments n z) : (avg n z)^2 ≤ second n z := by
  let r := avg n z
  have h := integral_mono_ae ((hz.first.const_mul (2*r)).sub
    (hz.prob.integrable.const_mul (r^2))) hz.square (by
      filter_upwards [hz.prob.nonneg] with x hx
      change 2*r*(n x*z x)-r^2*n x ≤ n x*z x^2
      nlinarith only [mul_nonneg hx (sq_nonneg (z x-r))])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hz.first.const_mul (2*r)) (hz.prob.integrable.const_mul (r^2)),
    integral_const_mul,integral_const_mul,hz.prob.mass] at h
  unfold r at h
  unfold avg at h ⊢
  unfold second
  nlinarith only [h]

theorem q_point (hβ : 0 ≤ β) (hb : β ≤ 1/2) (x : ℝ) (hn : 0 ≤ n x) :
    let v := zeta phiZero β n x
    v^2 ≤ v^2 / gauss x ∧ v^2 / gauss x ≤ v + n x / phiZero := by
  intro v
  obtain ⟨hg,hg'⟩ := gauss_bounds x
  refine ⟨(le_div_iff₀ hg).mpr (mul_le_of_le_one_right (sq_nonneg _) hg'),?_⟩
  let a := n x / phiZero / gauss x
  have ha := div_nonneg hn phiZero_pos.le
  have h0 : 0 ≤ a := div_nonneg ha hg.le
  have e : v = gauss x * a^β := by
    unfold v a zeta
    rw [rpow_sub hg,rpow_one,div_rpow ha hg.le]
    ring
  have h : a^(β*2) ≤ a^β + a := by
    rcases le_total a 1 with h|h
    · exact (rpow_le_rpow_of_exponent_ge' h0 h hβ (by linarith : β ≤ β*2)).trans
        (le_add_of_nonneg_right h0)
    · have hh := rpow_le_rpow_of_exponent_le h (show β*2 ≤ 1 by linarith)
      rw [rpow_one] at hh
      exact hh.trans (le_add_of_nonneg_left (rpow_nonneg h0 _))
  have e2 : (a^β)^2 = a^(β*2) := by
    simpa using (Real.rpow_mul_natCast h0 β 2).symm
  have e3 : gauss x*a = n x/phiZero := by unfold a; field_simp
  rw [e,mul_pow,e2,show gauss x ^ 2 * a^(β*2) / gauss x = gauss x * a^(β*2) by field_simp]
  exact (mul_le_mul_of_nonneg_left h hg.le).trans_eq (by rw [mul_add,e3])

theorem q_chain (hn : Density n) (hβ : 0 ≤ β) (hb : β ≤ 1/2) :
    let v := zeta phiZero β n
    let Q := avg n (fun x => (v x)^2/gauss x)
    Integrable (fun x => n x*((v x)^2/gauss x)) ∧
      (avg n v)^2 ≤ second n v ∧ second n v ≤ Q ∧ Q ≤ avg n v + diag n / phiZero ∧
      avg n v + diag n / phiZero ≤ avg n v + 3*diag n := by
  intro v Q
  have hv : Moments n v := zeta_moments phiZero_pos hn hβ hb
  have hi := hv.first.add (hn.square.div_const phiZero)
  have hp : ∀ᵐ x ∂volume, n x*(v x)^2 ≤ n x*((v x)^2/gauss x) ∧
      n x*((v x)^2/gauss x) ≤ n x*v x+n x*n x/phiZero := by
    filter_upwards [hn.nonneg] with x hx
    have hh := q_point hβ hb x hx
    exact ⟨mul_le_mul_of_nonneg_left hh.1 hx,
      (mul_le_mul_of_nonneg_left hh.2 hx).trans_eq (by unfold v; ring)⟩
  have hQ : Integrable (fun x => n x*((v x)^2/gauss x)) := by
    refine hi.mono' (hn.integrable.aemeasurable.mul
      ((hv.meas.aemeasurable.pow_const (2:ℕ)).div gauss_meas.aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [hn.nonneg,hp] with x hx hh
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx
      (div_nonneg (sq_nonneg _) (gauss_bounds x).1.le))]
    exact hh.2
  refine ⟨hQ,jensen_sq hv,integral_mono_ae hv.square hQ (hp.mono fun _ h => h.1),?_,?_⟩
  · have hh := integral_mono_ae hQ hi (hp.mono fun _ h => h.2)
    simp only [Pi.add_apply] at hh
    rw [integral_add hv.first (hn.square.div_const phiZero),integral_div] at hh
    simpa only [Q,avg,diag,pow_two] using hh
  · refine add_le_add le_rfl ?_
    have hd : 0 ≤ diag n := integral_nonneg fun x => sq_nonneg _
    have hs : √(2*π) ≤ 3 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith [Real.pi_lt_d2]
    rw [phiZero,div_div_eq_mul_div,div_one, mul_comm (diag n)]
    exact mul_le_mul_of_nonneg_right hs hd

theorem z_bounds (hn : Density n) :
    let Z := avg n (fun x => gauss x*(1-gauss x))
    0 ≤ Z ∧ Z ≤ avg n gauss ∧ Z ≤ 1/4 ∧ (avg n gauss)^2 ≤ avg n gauss - Z := by
  intro Z
  have hg := zeta_moments phiZero_pos hn (le_refl 0) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [zeta_zero] at hg
  have hi : Integrable (fun x => n x*(gauss x*(1-gauss x))) := by
    refine (hg.first.sub hg.square).congr ?_
    filter_upwards with x
    change n x*gauss x - n x*gauss x^2 = _
    ring
  have e : Z = avg n gauss - second n gauss := by
    unfold avg second
    rw [← integral_sub hg.first hg.square]
    apply integral_congr_ae
    filter_upwards with x
    change n x*(gauss x*(1-gauss x)) = n x*gauss x - n x*gauss x^2
    ring
  have h := jensen_sq hg
  refine ⟨integral_nonneg_of_ae ?_,by linarith [sq_nonneg (avg n gauss)],?_,by linarith⟩
  · filter_upwards [hn.nonneg] with x hx
    exact mul_nonneg hx (mul_nonneg (gauss_bounds x).1.le (sub_nonneg.mpr (gauss_bounds x).2))
  · have hb := integral_mono_ae hi (hn.integrable.const_mul (1/4)) (by
      filter_upwards [hn.nonneg] with x hx
      change n x*(gauss x*(1-gauss x)) ≤ 1/4*n x
      nlinarith only [mul_nonneg hx (sq_nonneg (gauss x-1/2))])
    rw [integral_const_mul,hn.mass,mul_one] at hb
    exact hb

#print axioms q_chain
#print axioms z_bounds
end CertMoments

