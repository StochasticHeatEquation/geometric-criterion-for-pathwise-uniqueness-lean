import Unified.Theory07.Powers
import SheTheorem.HeatKernel
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
open Real MeasureTheory Filter SheTheorem
open Unified.Theory07
namespace SHEUnified.Group24.PowersFull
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

/-- Applying the local estimate at unit price controls the Q weight without
    calling support-test bounds or assuming Q integrability. -/
theorem q_integrable (hn : Density n) (hb : 0 ≤ β) (hp : β ≤ 1/2) :
    let z := zeta phiZero β n
    Integrable (fun v => n v * (z v^2/gauss v)) := by
  intro z
  have hz := zeta_moments phiZero_pos hn hb hp
  have hi := (hn.square.div_const phiZero).add (hz.first.const_mul (L1 1 β β))
  refine hi.mono' (hn.integrable.aemeasurable.mul
    ((hz.meas.aemeasurable.pow_const (2:ℕ)).div gauss_meas.aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [hn.nonneg] with v hv
  have h := mul_le_mul_of_nonneg_left
    (one_point zero_le_one hb le_rfl le_rfl hp (fun _ => le_rfl) hv) hv
  change ‖n v*(z v^2 / gauss v)‖ ≤ n v*n v/phiZero+L1 1 β β*(n v*z v)
  rw [Real.norm_of_nonneg (mul_nonneg hv (div_nonneg (sq_nonneg _) (gauss_bounds v).1.le))]
  change n v*(1*(z v^2 / gauss v) - L1 1 β β * z v) ≤ n v*(n v/phiZero) at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem first_bound (hn : Density n) (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p)
    (hp : p ≤ 1/2) (hx : 0 ≤ x) (hy : 0 ≤ y) (hfx : finiteAt x p) (hfy : finiteAt y p) :
    let z := zeta phiZero β n
    let H := avg n (fun v => z v * gauss v)
    x * second n z - L1 x q p * H + y * (avg n (fun v => z v^2/gauss v) - second n z) -
      L1 y q p * (avg n z - H) ≤ diag n / phiZero := by
  intro z H
  have hQ := q_integrable hn (hq.trans hl) (hu.trans hp)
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

def centeredMoment (n : ℝ → ℝ) := avg n (fun x => x^2) - (avg n id)^2

theorem centered (hn : Density n) (h₂ : Integrable (fun v => n v * v^2)) :
    let c := avg n id
    Integrable (fun v => n v * (c-v)^2) ∧
      (∫ v, n v * (c-v)^2) = centeredMoment n := by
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
  refine lt_of_le_of_ne (integral_nonneg_of_ae (hn.nonneg.and hz.pos |>.mono fun v h => mul_nonneg h.1 h.2)) ?_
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
    -((1-β)*avg n (fun v => v^2) + β*log a + β*centeredMoment n/a)/2 ≤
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
  change (-(1-β)/2) * avg n (fun v => v^2) + (-β/(2*a))*centeredMoment n +
    (-β*log a/2 - log r)*1 ≤ r/r-1 + β*(1-1) at h
  rw [div_self hr.ne'] at h
  change _ ≤ log r
  field_simp at h ⊢
  linarith only [h]

theorem log_bound (hn : Density n) (h₂ : Integrable (fun v => n v * v^2))
    (hb : 0 ≤ β) (hp : β ≤ 1/2) (ha : 0 < a) :
    -((1-β)*avg n (fun v => v^2) + β*log a + β*centeredMoment n/a)/2 ≤
      log (avg n (zeta phiZero β n)) :=
  log_via_mass hn h₂ hb hp ha (integrable_heatKernel_sub ha _) (integral_heatKernel_sub ha _)

/-- h = 1/u - i in the extended reals, with u = 0 interpreted as infinity.
    Only i = 0 and i = 1 enter the estimates. -/
def exponentAt (i : ℕ) (u : ℝ) : EReal :=
  if u = 0 then ⊤ else ((1/u - (i:ℝ) : ℝ) : EReal)

/-- Original endpoint cost. The application only uses h in [1,+∞]. -/
def Y (t : ℝ) (h : EReal) : EReal :=
  if h = ⊤ then (t : EReal) else
    if h = 1 then (if t ≤ 1 then 0 else ⊤) else
      (((h.toReal - 1) * (t / h.toReal) ^ (h.toReal / (h.toReal-1)) : ℝ) : EReal)

def L (i : ℕ) (t q p : ℝ) : EReal :=
  max (Y t (exponentAt i q)) (Y t (exponentAt i p))

theorem Y_top (t : ℝ) : Y t ⊤ = (t : EReal) := by simp [Y]

theorem Y_one (t : ℝ) : Y t 1 = if t ≤ 1 then 0 else ⊤ := by
  have h : (1:EReal) ≠ ⊤ := by rw [← EReal.coe_one]; exact EReal.coe_ne_top _
  rw [Y,ite_eq_right h,ite_eq_left rfl]

theorem Y_interior (t : ℝ) {h : ℝ} (hh : 1 < h) :
    Y t (h : EReal) = (((h-1)*(t/h)^(h/(h-1)) : ℝ) : EReal) := by
  simp [Y,hh.ne']

theorem Y_at_zero (i : ℕ) (t : ℝ) : Y t (exponentAt i 0) = (t : EReal) := by
  simp [exponentAt,Y_top]

theorem Y_at_half (t : ℝ) :
    Y t (exponentAt 1 (1/2)) = if t ≤ 1 then 0 else ⊤ := by
  rw [show exponentAt 1 (1/2) = 1 by norm_num [exponentAt],Y_one]

theorem zeroth_endpoint (t : ℝ) (hq : 0 ≤ q) (h : q ≤ 1/2) :
    Y t (exponentAt 0 q) = (endpointCost t q : EReal) := by
  rcases hq.eq_or_lt with hz|hz
  · simp [← hz,Y_at_zero,endpointCost]
  have hc : 1 < 1/q := (lt_div_iff₀ hz).mpr (by linarith)
  rw [exponentAt,ite_eq_right hz.ne',Nat.cast_zero,sub_zero,Y_interior t hc,
    endpointCost,ite_eq_right hz.ne']

theorem first_endpoint (t : ℝ) (hq : 0 ≤ q) (h : q ≤ 1/2) (hf : finiteAt t q) :
    Y t (exponentAt 1 q) = (cost t q : EReal) := by
  rcases hq.eq_or_lt with hz|hz
  · rw [← hz,Y_at_zero]
    norm_num [cost,expo,endpointCost]
  rcases h.eq_or_lt with hh | hh
  · have ht := hf hh
    rw [hh,Y_at_half,ite_eq_left ht]
    norm_num [cost]
  have he : 1 < 1/q-1 := by
    have hq2 : 2 < 1/q := (lt_div_iff₀ hz).mpr (by linarith)
    linarith
  have hq' : 0 < expo q := div_pos hz (by linarith)
  have hx : 1 / expo q = 1/q-1 := by
    unfold expo
    field_simp
  rw [exponentAt,ite_eq_right hz.ne',Nat.cast_one,Y_interior t he,
    cost,ite_eq_right hh.ne,endpointCost,ite_eq_right hq'.ne',hx]

theorem lift_max (a b : ℝ) :
    max (a:EReal) (b:EReal) = ((max a b : ℝ) : EReal) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  rw [max_eq_left h,max_eq_left (EReal.coe_le_coe_iff.mpr h)]

theorem L_zero (t : ℝ) (hq : 0 ≤ q) (hle : q ≤ p) (hp : p ≤ 1/2) :
    L 0 t q p = (Lzero t q p : EReal) := by
  rw [L,zeroth_endpoint t hq (hle.trans hp),zeroth_endpoint t (hq.trans hle) hp,lift_max,Lzero]

theorem L_one (t : ℝ) (hq : 0 ≤ q) (hle : q ≤ p) (hp : p ≤ 1/2) :
    L 1 t q p = if p = 1/2 ∧ 1 < t then ⊤ else (L1 t q p : EReal) := by
  by_cases h : p = 1/2 ∧ 1 < t
  · rw [ite_eq_left h,L,h.1,Y_at_half,ite_eq_right (not_le.mpr h.2),max_eq_right le_top]
  have hf : finiteAt t p := fun e => le_of_not_gt fun h' => h ⟨e,h'⟩
  have hf' : finiteAt t q := fun e => hf (by linarith)
  rw [ite_eq_right h,L,first_endpoint t hq (hle.trans hp) hf',
    first_endpoint t (hq.trans hle) hp hf,lift_max,L1]

theorem L_zero_finite (t : ℝ) (hq : 0 ≤ q) (hle : q ≤ p) (hp : p ≤ 1/2) :
    L 0 t q p ≠ ⊤ ∧ L 0 t q p ≠ ⊥ := by
  rw [L_zero t hq hle hp]
  exact ⟨EReal.coe_ne_top _,EReal.coe_ne_bot _⟩

theorem L_one_finite_iff (t : ℝ) (hq : 0 ≤ q) (hle : q ≤ p) (hp : p ≤ 1/2) :
    L 1 t q p ≠ ⊤ ↔ (p = 1/2 → t ≤ 1) := by
  rw [L_one t hq hle hp]
  by_cases h : p = 1/2 ∧ 1 < t
  · simp [h.1,h.2,not_le.mpr h.2]
  rw [ite_eq_right h]
  exact iff_of_true (EReal.coe_ne_top _) (fun e => le_of_not_gt fun h' => h ⟨e,h'⟩)

theorem L_one_real (t : ℝ) (hq : 0 ≤ q) (hle : q ≤ p) (hp : p ≤ 1/2)
    (ht : L 1 t q p ≠ ⊤) : L 1 t q p = (L1 t q p : EReal) := by
  have hf := (L_one_finite_iff t hq hle hp).mp ht
  rw [L_one t hq hle hp,ite_eq_right (fun h => (not_lt.mpr (hf h.1)) h.2)]

theorem exponent_range (i : ℕ) (hi : i ≤ 1) (hq : 0 ≤ q) (hp : q ≤ 1/2) :
    1 ≤ exponentAt i q ∧ (exponentAt i q = ⊤ ↔ q = 0) := by
  rcases hq.eq_or_lt with h|h
  · simp [← h,exponentAt]
  have hi' : (i:ℝ) ≤ 1 := by exact_mod_cast hi
  have h' : 2 ≤ 1 / q := (le_div_iff₀ h).mpr (by linarith)
  rw [exponentAt,ite_eq_right h.ne']
  exact ⟨by rw [← EReal.coe_one,EReal.coe_le_coe_iff]; linarith,
    iff_of_false (EReal.coe_ne_top _) h.ne'⟩

theorem L_one_ne_bot (t : ℝ) (hq : 0 ≤ q) (hle : q ≤ p) (hp : p ≤ 1/2) :
    L 1 t q p ≠ ⊥ := by
  rw [L_one t hq hle hp]
  split
  · exact top_ne_bot
  exact EReal.coe_ne_bot _

/-- Exact square of the truncated density, with the same untruncated n. -/
theorem truncation_sq (n z : ℝ → ℝ) (τ : ℝ) :
    (fun v => (truncation n z τ v)^2) =
      (fun v => (max (1-τ*z v) 0)^2 * (n v)^2) := by
  funext v
  rw [truncation,cut,mul_pow,mul_comm]

theorem truncation_diag (n z : ℝ → ℝ) (τ : ℝ) :
    diag (truncation n z τ) = ∫ v, (max (1-τ*z v) 0)^2 * (n v)^2 := by
  unfold diag
  rw [truncation_sq]

/-- All possibly singular terms of the estimate have genuine integrals. -/
theorem weights_integrable (hn : Density n) (hb : 0 ≤ β) (hp : β ≤ 1/2)
    (ht : 0 < τ) :
    let z := zeta phiZero β n
    let P := fun u : ℝ => 1 - (max (1-τ*u) 0)^2
    Integrable (fun v => (n v)^2) ∧
    Integrable (fun v => n v * gauss v) ∧
    Integrable (fun v => n v * z v) ∧
    Integrable (fun v => n v * z v^2) ∧
    Integrable (fun v => n v * (z v^2 / gauss v)) ∧
    Integrable (fun v => n v * (z v * gauss v)) ∧
    Integrable (fun v => n v * (z v * (P (z v))^β)) ∧
    Integrable (fun v => (max (1-τ*z v) 0)^2 * (n v)^2) := by
  intro z P
  have hz := zeta_moments phiZero_pos hn hb hp
  have hG : ∀ᵐ v ∂volume, ‖gauss v‖ ≤ 1 := by
    exact Eventually.of_forall fun v => by
      rw [norm_eq_abs,abs_of_pos (gauss_bounds v).1]
      exact (gauss_bounds v).2
  have hcut := (truncation_integrable hz ht).2
  refine ⟨by simpa only [pow_two] using hn.square,
      hn.integrable.mul_bdd gauss_meas hG,hz.first,hz.square,q_integrable hn hb hp,
      ?_,powered_integrable hz ht hb,?_⟩
  · simp only [← mul_assoc]
    exact hz.first.mul_bdd gauss_meas hG
  rw [← truncation_sq]
  exact (memLp_two_iff_integrable_sq hcut.aestronglyMeasurable).mp hcut

theorem first_original (hn : Density n) (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p)
    (hp : p ≤ 1/2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hfx : L 1 x q p ≠ ⊤) (hfy : L 1 y q p ≠ ⊤) :
    let z := zeta phiZero β n
    let H := avg n (fun v => z v * gauss v)
    let B := second n z
    let Q := avg n (fun v => z v^2/gauss v)
    let r := avg n z
    x*B - (L 1 x q p).toReal*H + y*(Q-B) -
      (L 1 y q p).toReal*(r-H) ≤ diag n / phiZero := by
  intro z H B Q r
  have hle := hl.trans hu
  rw [L_one_real x hq hle hp hfx,L_one_real y hq hle hp hfy,
    EReal.toReal_coe,EReal.toReal_coe]
  exact first_bound hn hq hl hu hp hx hy
    ((L_one_finite_iff x hq hle hp).mp hfx) ((L_one_finite_iff y hq hle hp).mp hfy)

theorem second_original (hn : Density n) (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p)
    (hp : p ≤ 1/2) (ht : 0 ≤ t) (hτ : 0 < τ) :
    let z := zeta phiZero β n
    let P := fun u : ℝ => 1 - (max (1-τ*u) 0)^2
    phiZero * (t * avg n (fun v => z v * (P (z v))^β) - avg n gauss * (L 0 t q p).toReal) ≤
      diag n - ∫ v, (max (1-τ*z v) 0)^2 * (n v)^2 := by
  intro z P
  rw [L_zero t hq (hl.trans hu) hp, EReal.toReal_coe,← truncation_diag]
  exact second_bound hn hτ ht hq hl hu hp

/-- The convention also holds on the zero sets of the density and of the loss. -/
theorem zero_power (n : ℝ → ℝ) (τ : ℝ) :
    zeta phiZero 0 n = gauss ∧
    (∀ z : ℝ, (1 - (max (1-τ*z) 0)^2)^(0:ℝ) = 1) ∧
    (fun v => powered τ 0 (zeta phiZero 0 n v)) = gauss := by
  rw [zeta_zero]
  refine ⟨rfl,fun _ => Real.rpow_zero _,?_⟩
  funext v
  rw [powered,Real.rpow_zero,mul_one]

/-- Complete certificate power estimates. The three tests have independent
    arguments. All quantities use the same n, β, and the same pair of endpoints.
    L 0 is always finite by L_zero_finite. -/
theorem cert_powers (hn : Density n) (h₂ : Integrable (fun v => n v * v^2))
    (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p) (hp : p ≤ 1/2) :
    let z := zeta phiZero β n
    let r := avg n z
    let m := avg n (fun v => v^2)
    let w := centeredMoment n
    let G := avg n gauss
    let H := avg n (fun v => z v * gauss v)
    let B := second n z
    let Q := avg n (fun v => z v^2 / gauss v)
    let D := diag n
    0 < r ∧
    (∀ a : ℝ, 0 < a → -((1-β)*m + β*log a + β*w/a)/2 ≤ log r) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → L 1 x q p ≠ ⊤ → L 1 y q p ≠ ⊤ →
      x*B - (L 1 x q p).toReal*H + y*(Q-B) - (L 1 y q p).toReal*(r-H) ≤ D/phiZero) ∧
    (∀ t τ : ℝ, 0 ≤ t → 0 < τ →
      let P := fun u : ℝ => 1 - (max (1-τ*u) 0)^2
      phiZero*(t*avg n (fun v => z v*(P (z v))^β) - G*(L 0 t q p).toReal) ≤
        D - ∫ v, (max (1-τ*z v) 0)^2 * (n v)^2) := by
  exact ⟨r_pos hn (hq.trans hl) (hu.trans hp),
    fun _ ha => log_bound hn h₂ (hq.trans hl) (hu.trans hp) ha,
    fun _ _ hx hy hfx hfy => first_original hn hq hl hu hp hx hy hfx hfy,
    fun _ _ ht hτ => second_original hn hq hl hu hp ht hτ⟩

/-- Same theorem on an unbundled real density, in ordinary Lebesgue integrals. -/
theorem cert_powers_integral (hn : ∀ᵐ v ∂volume, 0 ≤ n v) (hm : (∫ v, n v) = 1)
    (hL : MemLp n 2 volume) (h₂ : Integrable (fun v => n v * v^2))
    (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p) (hp : p ≤ 1/2) :
    let φ₀ : ℝ := 1 / √(2*π)
    let g := fun v : ℝ => exp (-(v^2)/2)
    let ζ := fun v : ℝ => (g v)^(1-β) * (n v/φ₀)^β
    let m := ∫ v, n v * v^2
    let w := m - (∫ v, n v * v)^2
    let r := ∫ v, n v * ζ v
    let G := ∫ v, n v * g v
    let H := ∫ v, n v * (ζ v * g v)
    let B := ∫ v, n v * (ζ v)^2
    let Q := ∫ v, n v * ((ζ v)^2/g v)
    let D := ∫ v, (n v)^2
    0 < r ∧
    (∀ a : ℝ, 0 < a → -((1-β)*m + β*log a + β*w/a)/2 ≤ log r) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → L 1 x q p ≠ ⊤ → L 1 y q p ≠ ⊤ →
      x*B - (L 1 x q p).toReal*H + y*(Q-B) - (L 1 y q p).toReal*(r-H) ≤ D/φ₀) ∧
    (∀ t τ : ℝ, 0 ≤ t → 0 < τ →
      let P := fun u : ℝ => 1 - (max (1-τ*u) 0)^2
      φ₀*(t*(∫ v, n v * (ζ v*(P (ζ v))^β)) - G*(L 0 t q p).toReal) ≤
        D - ∫ v, (max (1-τ*ζ v) 0)^2 * (n v)^2) := by
  have hi : Integrable n := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  exact cert_powers ⟨hn,hi,hm,hL.integrable_mul hL⟩ h₂ hq hl hu hp

/-- Both exponents may be zero. In that case each endpoint cost is t. -/
theorem zero_endpoints (i : ℕ) (t : ℝ) : L i t 0 0 = t := by
  rw [L,Y_at_zero,max_self]

theorem L_nonneg (i : ℕ) (hi : i ≤ 1) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hle : q ≤ p) (hp : p ≤ 1/2) : 0 ≤ L i t q p := by
  have bound (h : EReal) (hh : 1 ≤ h) : 0 ≤ Y t h := by
    by_cases e : h = ⊤
    · rw [e,Y_top,← EReal.coe_zero,EReal.coe_le_coe_iff]
      exact ht
    rcases hh.eq_or_lt with he|he
    · rw [← he,Y_one]
      split
      · exact le_rfl
      exact le_top
    have notbot : h ≠ ⊥ := ne_of_gt (bot_lt_iff_ne_bot.mpr (show (1:EReal) ≠ ⊥ by
      rw [← EReal.coe_one]; exact EReal.coe_ne_bot _) |>.trans he)
    have eh := EReal.coe_toReal e notbot
    have hr : 1 < h.toReal := by
      rw [← EReal.coe_lt_coe_iff,EReal.coe_one,eh]
      exact he
    conv_rhs => rw [← eh,Y_interior t hr]
    rw [← EReal.coe_zero,EReal.coe_le_coe_iff]
    exact mul_nonneg (sub_nonneg.mpr hr.le)
      (Real.rpow_nonneg (div_nonneg ht (by linarith)) _)
  exact (bound _ (exponent_range i hi hq (hle.trans hp)).1).trans (le_max_left _ _)

/-- At β=0 the lower endpoint must be zero. Here H=B and Q=r=G.
    This specialization also covers q=p=0 and a zero loss. -/
theorem cert_powers_zero (hn : Density n) (h₂ : Integrable (fun v => n v * v^2))
    (hp₀ : 0 ≤ p) (hp : p ≤ 1/2) :
    let G := avg n gauss
    let B := second n gauss
    0 < G ∧ -(avg n (fun v => v^2))/2 ≤ log G ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → L 1 x 0 p ≠ ⊤ → L 1 y 0 p ≠ ⊤ →
      x*B - (L 1 x 0 p).toReal*B + y*(G-B) - (L 1 y 0 p).toReal*(G-B) ≤
        diag n/phiZero) ∧
    (∀ t τ : ℝ, 0 ≤ t → 0 < τ →
      phiZero*(t*G - G*(L 0 t 0 p).toReal) ≤
        diag n - ∫ v, (max (1-τ*gauss v) 0)^2 * (n v)^2) := by
  intro G B
  obtain ⟨hr,hm,hf,hs⟩ := cert_powers hn h₂ (q := 0) (β := 0) le_rfl le_rfl hp₀ hp
  have hQ : avg n (fun v => gauss v ^ 2 / gauss v) = G := by
    unfold G avg
    apply integral_congr_ae
    filter_upwards with v
    have h := (gauss_bounds v).1
    field_simp
  have hB : avg n (fun v => gauss v * gauss v) = B := by
    simp only [B,second,avg,pow_two]
  simp only [zeta_zero] at hr hm hf hs
  refine ⟨hr,?_,?_,?_⟩
  · simpa only [G,sub_zero,one_mul,zero_mul,zero_div,add_zero] using hm 1 zero_lt_one
  · rw [hQ,hB] at hf
    exact hf
  · intro t τ ht hτ
    simpa only [Real.rpow_zero,mul_one,G] using hs t τ ht hτ

end SHEUnified.Group24.PowersFull
end
