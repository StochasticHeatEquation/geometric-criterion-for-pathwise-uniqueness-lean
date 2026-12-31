import Unified.R7.Support24

noncomputable section
open Real MeasureTheory Filter SheTheorem
open Unified.Theory07 Unified.Theory07.Grid
namespace SHEUnified.Group24.R7Powers
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a p q β t τ x y r : ℝ} {n : ℝ → ℝ}

-- a finite real representative at the singular endpoint, only under finiteAt.
def expo (β : ℝ) := β / (1-β)
def finiteAt (a β : ℝ) : Prop := β = 1/2 → a ≤ 1
def cost (a β : ℝ) := if β = 1/2 then 0 else endpointCost a (expo β)
def L1 (a q p : ℝ) := max (cost a q) (cost a p)

theorem young_lt (ha : 0 ≤ a) (hp : 0 ≤ p) (hp' : p < 1) (hz : 0 ≤ z) :
    a*z^p ≤ z + endpointCost a p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h, endpointCost,hz]
  have h1 : 0 < 1-p := by linarith
  have hc := Real.holderConjugate_one_div h h1 (by ring)
  have ht := Real.young_inequality_of_nonneg (rpow_nonneg hz p)
    (show 0 ≤ a/(1/p) by positivity) hc
  rw [← rpow_mul hz, mul_one_div_cancel h.ne', rpow_one] at ht
  have hq : (1/p)/(1/p-1) = 1/(1-p) := by
    have hh : 0 < 1/p-1 := sub_pos.mpr ((lt_div_iff₀ h).mpr (by linarith))
    field_simp
  rw [endpointCost,ite_eq_right h.ne',hq]
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1/p by positivity)
  convert hm using 1 <;> field_simp

theorem expo_mono (h : q ≤ p) (hp : p ≤ 1/2) : expo q ≤ expo p := by
  rw [expo,expo,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem young (ha : 0 ≤ a) (hb : 0 ≤ β) (hp : β ≤ 1/2) (hf : finiteAt a β)
    (ht : 0 ≤ t) : a * t^(expo β) ≤ t + cost a β := by
  rcases hp.eq_or_lt with e | h
  · have he := hf e
    rw [cost,ite_eq_left e,show expo β = 1 by rw [expo,e]; norm_num,rpow_one,add_zero]
    exact mul_le_of_le_one_left ht he
  rw [cost,ite_eq_right h.ne]
  exact young_lt ha (div_nonneg hb (by linarith)) ((div_lt_iff₀ (by linarith : 0 < 1-β)).mpr
    (by linarith)) ht

theorem envelope (ha : 0 ≤ a) (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p)
    (hp : p ≤ 1/2) (hf : finiteAt a p) (ht : 0 ≤ t) :
    a * t^β ≤ t^(1-β) + L1 a q p := by
  have hb := hq.trans hl
  have h : 0 < 1-β := by linarith
  let u := t^(1-β)
  have hu0 : 0 ≤ u := rpow_nonneg ht _
  have he : t^β = u^(expo β) := by
    unfold u expo
    rw [← rpow_mul ht, mul_div_cancel₀ _ h.ne']
  rw [he]
  rcases le_total u 1 with h1|h1
  · have h0 : 0 ≤ expo q := div_nonneg hq (by linarith)
    have hq' : finiteAt a q := fun e => hf (by linarith)
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge' hu0 h1 h0
      (expo_mono hl (hu.trans hp))) ha).trans
      ((young ha hq (hl.trans (hu.trans hp)) hq' hu0).trans
        (add_le_add_right (le_max_left _ _) _))
  · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1 (expo_mono hu hp)) ha).trans
      ((young ha (hb.trans hu) hp hf hu0).trans (add_le_add_right (le_max_right _ _) _))

theorem one_point (ha : 0 ≤ a) (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p)
    (hp : p ≤ 1/2) (hf : finiteAt a p) {v : ℝ} (hn : 0 ≤ n v) :
    let z := zeta phiZero β n v
    a * (z^2 / gauss v) - L1 a q p * z ≤ n v / phiZero := by
  intro z
  have hg := (gauss_bounds v).1
  have hφ := phiZero_pos
  let w := n v/phiZero / gauss v
  have hw : 0 ≤ w := by unfold w; positivity
  have he : z = gauss v * w^β := by
    unfold z zeta w
    rw [rpow_sub hg,rpow_one,div_rpow (div_nonneg hn hφ.le) hg.le]
    ring
  have hz : 0 ≤ z := by rw [he]; exact mul_nonneg hg.le (rpow_nonneg hw _)
  have h1 : z * w^(1-β) = n v/phiZero := by
    rw [he,mul_assoc,← rpow_add_of_nonneg hw (hq.trans hl) (by linarith),
      show β+(1-β)=1 by ring,rpow_one]
    exact mul_div_cancel₀ _ hg.ne'
  have h2 : z * w^β = z^2 / gauss v := by rw [he]; field_simp
  have h := mul_le_mul_of_nonneg_left (envelope ha hq hl hu hp hf hw) hz
  rw [mul_add,h1,mul_left_comm z a,h2] at h
  linarith only [h]

theorem first_bound (hn : Density n) (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p)
    (hp : p ≤ 1/2) (hx : 0 ≤ x) (hy : 0 ≤ y) (hfx : finiteAt x p) (hfy : finiteAt y p) :
    let z := zeta phiZero β n
    let H := avg n (fun v => z v * gauss v)
    x * second n z - L1 x q p * H + y * (avg n (fun v => z v^2/gauss v) - second n z) -
      L1 y q p * (avg n z - H) ≤ diag n / phiZero := by
  intro z H
  obtain ⟨hQ,_,_,_⟩ := SHEUnified.Group24.R7Support.large_bounds hn (hq.trans hl) (hu.trans hp)
  have hz : Moments n z := zeta_moments phiZero_pos hn (hq.trans hl) (hu.trans hp)
  have hh : Integrable (fun v => n v * (z v * gauss v)) := by
    simp only [← mul_assoc]
    refine hz.first.mul_bdd gauss_meas (c := 1) ?_
    exact Eventually.of_forall fun v => by
      rw [norm_eq_abs,abs_of_pos (gauss_bounds v).1]
      exact (gauss_bounds v).2
  have hd : Integrable (fun v => n v ^ 2) := by simpa only [pow_two] using hn.square
  have hA := hz.square.const_mul x
  have hB := hh.const_mul (L1 x q p)
  have hC := (hQ.sub hz.square).const_mul y
  have hE := (hz.first.sub hh).const_mul (L1 y q p)
  unfold H avg second diag
  rw [← integral_const_mul x,← integral_const_mul (L1 x q p), ← integral_sub' hA hB,
    ← integral_sub' hQ hz.square, ← integral_const_mul y,← integral_add' (hA.sub hB) hC,
    ← integral_sub' hz.first hh,← integral_const_mul (L1 y q p),
    ← integral_sub' ((hA.sub hB).add hC) hE,← integral_div]
  refine integral_mono_ae (((hA.sub hB).add hC).sub hE) (hd.div_const _) ?_
  filter_upwards [hn.nonneg] with v hv
  obtain ⟨hg,hg'⟩ := gauss_bounds v
  have e : gauss v * ((z v)^2 / gauss v) = (z v)^2 := mul_div_cancel₀ _ hg.ne'
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (one_point hx hq hl hu hp hfx hv) (mul_nonneg hv hg.le))
    (mul_le_mul_of_nonneg_left (one_point hy hq hl hu hp hfy hv)
      (mul_nonneg hv (sub_nonneg.mpr hg')))
  simp only [Pi.sub_apply,Pi.add_apply]
  unfold z at *
  field_simp [hg.ne',phiZero_pos.ne'] at h ⊢
  convert h using 1 <;> ring

theorem second_bound (hn : Density n) (ht : 0 < τ) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p) (hp : p ≤ 1/2) :
    let z := zeta phiZero β n
    phiZero * (a * avg n (fun x => powered τ β (z x)) - avg n gauss * Lzero a q p) ≤
      diag n - diag (truncation n z τ) :=
  cert_powers_loss phiZero_pos hn ht ha hq hl hu hp

theorem first_integrable (hn : Density n) (h₂ : Integrable (fun v => n v * v^2)) :
    Integrable (fun v => n v * v) := by
  refine (hn.integrable.add h₂).mono'
    (hn.integrable.aemeasurable.mul measurable_id.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hn.nonneg] with v hv
  simp only [Pi.add_apply,norm_eq_abs,abs_mul,abs_of_nonneg hv]
  have h : |v| ≤ 1 + v^2 := by nlinarith [sq_nonneg (|v|-1),sq_abs v,sq_nonneg v]
  simpa only [mul_add,mul_one] using (mul_le_mul_of_nonneg_left h hv)

theorem centered (hn : Density n) (h₂ : Integrable (fun v => n v * v^2)) :
    let c := avg n id
    Integrable (fun v => n v * (c-v)^2) ∧
      (∫ v, n v * (c-v)^2) = width n := by
  intro c
  have h₁ := first_integrable hn h₂
  have he : (fun v => n v * (c-v)^2) =
      (fun v => n v * v^2 - 2*c*(n v*v) + c^2 * n v) := by funext v; ring
  rw [he]
  have hi := h₁.const_mul (2*c)
  have hj := hn.integrable.const_mul (c^2)
  refine ⟨(h₂.sub hi).add hj,?_⟩
  have e := integral_add' (h₂.sub hi) hj
  rw [integral_sub' h₂ hi,integral_const_mul,integral_const_mul,hn.mass] at e
  simp only [Pi.add_apply,Pi.sub_apply] at e
  rw [e]
  change avg n (fun v => v^2) - 2*c*c + c^2*1 = avg n (fun v => v^2) - c^2
  ring

theorem r_pos (hn : Density n) (hb : 0 ≤ β) (hp : β ≤ 1/2) :
    0 < avg n (zeta phiZero β n) := by
  have hz := zeta_moments phiZero_pos hn hb hp
  refine lt_of_le_of_ne (avg_nonneg hn hz.pos) ?_
  intro e
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (hn.nonneg.mono fun v hv => mul_nonneg hv
      (mul_nonneg (rpow_nonneg (gauss_bounds v).1.le (1-β))
        (rpow_nonneg (div_nonneg hv phiZero_pos.le) β))) hz.first).mp e.symm
  have h0 : n =ᵐ[volume] 0 := by
    filter_upwards [hn.nonneg,h] with v hv h
    change n v * zeta phiZero β n v = 0 at h
    rcases hv.eq_or_lt with e | pos
    · exact e.symm
    exact False.elim ((mul_pos pos (mul_pos (rpow_pos_of_pos (gauss_bounds v).1 _)
      (rpow_pos_of_pos (div_pos pos phiZero_pos) _))).ne' h)
  have he := integral_congr_ae h0
  rw [hn.mass] at he
  simp at he

theorem tangent {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    d*(log u - log d) ≤ u - d := by
  have h := log_le_sub_one_of_pos (div_pos hu hd)
  rw [log_div hu.ne' hd.ne'] at h
  apply (mul_le_mul_of_nonneg_left h hd.le).trans
  rw [mul_sub,mul_div_cancel₀ _ hd.ne',mul_one]

theorem gaussian_log (ha : 0 < a) (v : ℝ) :
    log (heatKernel a v) - log phiZero = -log a/2 - v^2/(2*a) := by
  rw [heatKernel, ite_eq_left ha,log_mul (by positivity) (exp_pos _).ne',
    log_inv,log_sqrt (by positivity),log_mul (by positivity) ha.ne',log_exp,
    phiZero,one_div,log_inv,log_sqrt (by positivity)]
  ring

theorem log_point (hb : 0 ≤ β) (ha : 0 < a) (hr : 0 < r) (c : ℝ) {v : ℝ}
    (hv : 0 ≤ n v) :
    (-(1-β)/2) * (n v * v^2) + (-β/(2*a)) * (n v * (c-v)^2) +
      (-β*log a/2 - log r)*n v ≤
      (n v * zeta phiZero β n v)/r - n v + β*(heatKernel a (c-v) - n v) := by
  rcases hv.eq_or_lt with e | hv
  · simp only [← e,zero_mul,mul_zero,zero_div,sub_zero,add_zero,zero_add]
    exact mul_nonneg hb (heatKernel_nonneg _ _)
  have h₁ := mul_le_mul_of_nonneg_left (tangent hv (heatKernel_pos ha (c-v))) hb
  have hg := (gauss_bounds v).1
  have hd := div_pos hv phiZero_pos
  have hz : 0 < zeta phiZero β n v :=
    mul_pos (rpow_pos_of_pos hg _) (rpow_pos_of_pos hd _)
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hz hr)) hv.le
  rw [log_div hz.ne' hr.ne',mul_sub,mul_sub,← mul_div_assoc,mul_one] at h₂
  have he : log (zeta phiZero β n v) =
      (1-β)*(-(v^2)/2)+β*(log (n v) - log phiZero) := by
    rw [zeta,log_mul (rpow_pos_of_pos hg _).ne' (rpow_pos_of_pos hd _).ne',
      log_rpow hg,log_rpow hd, log_div hv.ne' phiZero_pos.ne',gauss,log_exp]
  rw [he] at h₂
  have h₃ := congrArg (fun u => β*n v*u) (gaussian_log ha (c-v))
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem log_via_mass (hn : Density n) (h₂ : Integrable (fun v => n v * v^2))
    (hb : 0 ≤ β) (hp : β ≤ 1/2) (ha : 0 < a)
    (hInt : Integrable (fun v => heatKernel a (avg n id-v)))
    (hMass : (∫ v, heatKernel a (avg n id-v)) = 1) :
    -((1-β)*avg n (fun v => v^2) + β*log a + β*width n/a)/2 ≤
      log (avg n (zeta phiZero β n)) := by
  let c := avg n id
  let r := avg n (zeta phiZero β n)
  have hr : 0 < r := r_pos hn hb hp
  have hz := zeta_moments phiZero_pos hn hb hp
  obtain ⟨hc,he⟩ := centered hn h₂
  have hA := h₂.const_mul (-(1-β)/2)
  have hB := hc.const_mul (-β/(2*a))
  have hC := hn.integrable.const_mul (-β*log a/2 - log r)
  have hD := hz.first.div_const r
  have hE : Integrable (fun v => heatKernel a (c-v)) := hInt
  have h := integral_mono_ae ((hA.add hB).add hC)
    ((hD.sub hn.integrable).add ((hE.sub hn.integrable).const_mul β))
    (hn.nonneg.mono fun v hv => log_point hb ha hr c hv)
  rw [integral_add' (hA.add hB) hC,integral_add' hA hB,integral_const_mul,
    integral_const_mul,integral_const_mul,he, integral_add' (hD.sub hn.integrable)
      ((hE.sub hn.integrable).const_mul β), integral_sub' hD hn.integrable,integral_div,
    integral_const_mul,integral_sub' hE hn.integrable,hMass,hn.mass] at h
  change (-(1-β)/2) * avg n (fun v => v^2) + (-β/(2*a))*width n +
    (-β*log a/2 - log r)*1 ≤ r/r-1 + β*(1-1) at h
  rw [div_self hr.ne'] at h
  change _ ≤ log r
  field_simp at h ⊢
  linarith only [h]

theorem log_bound (hn : Density n) (h₂ : Integrable (fun v => n v * v^2))
    (hb : 0 ≤ β) (hp : β ≤ 1/2) (ha : 0 < a) :
    -((1-β)*avg n (fun v => v^2) + β*log a + β*width n/a)/2 ≤
      log (avg n (zeta phiZero β n)) :=
  log_via_mass hn h₂ hb hp ha (integrable_heatKernel_sub ha _) (integral_heatKernel_sub ha _)

end SHEUnified.Group24.R7Powers
end
