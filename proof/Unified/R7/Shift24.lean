import Unified.R7.Powers24
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
open Real MeasureTheory Filter
open Unified.Theory07 Unified.Theory07.Grid
namespace SHEUnified.Group24.R7Shift
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n : ℝ → ℝ} {A B b w L q β p t x θ s N ε : ℝ}

def D (A B : ℝ) := 1 + max A 0 + (74/100)*max B 0
def rad (A B L : ℝ) := √(D A B / L)
def step (A B L b : ℝ) := rad A B L / (112 * √(b*(1-b)))
def allowance (A B b : ℝ) := D A B / (4 * 112^2 * (1-b))
def h (p : ℝ) := 1/(1+p)
def normExp (p : ℝ) := 1/(1-h p)
def Q (A B L b θ t : ℝ) :=
  1-L*(t^2-2*b*θ*t+b*θ^2)+A*gauss t+B*(t^2*gauss t)
def F (A B L b w θ p t : ℝ) :=
  Q A B L b θ t * gauss t^(1-2*h p) * (1+w*gauss t)^(-h p)
def charge (s N p : ℝ) :=
  if p = 0 then 0 else N*(1-h p)*(N*h p/s)^(1/p)

def admissible (A B L b p θ : ℝ) : Prop :=
  if b = 0 then θ = 0 else if p = 0 then True else
    ∃ i : ℤ, -112 ≤ i ∧ i ≤ 112 ∧ θ = (i:ℝ) * step A B L b

def NormBound (f : ℝ → ℝ) (p N : ℝ) : Prop :=
  if p = 0 then (∀ᵐ t ∂volume, max (f t) 0 ≤ N) else
    Integrable (fun t => (max (f t) 0)^(normExp p)) ∧
    phiZero * (∫ t, (max (f t) 0)^(normExp p)) ≤ N^(normExp p)

structure Endpoint (A B L b w p N ε : ℝ) : Prop where
  pos : 0 < N
  nonneg : 0 ≤ ε
  gap : 0 < b*p → allowance A B b ≤ ε
  bounds : ∀ θ, admissible A B L b p θ → NormBound (F A B L b w θ p) p N

theorem hpos (hp : 0 ≤ p) : 0 < h p := by unfold h; positivity

theorem cost_id (hp : 0 < p) (hs : 0 < s) (hn : 0 < N) :
    (1-h p)*(h p/s)^(1/p)*N^(normExp p) = charge s N p := by
  have he : normExp p = 1 + 1/p := by
    unfold normExp h
    rw [show 1 - 1/(1+p) = p/(1+p) by field_simp; ring,one_div,inv_div]
    field_simp
    ring
  rw [charge,ite_eq_right hp.ne',he,rpow_add hn,rpow_one,mul_div_assoc,
    mul_rpow hn.le (div_nonneg (hpos hp.le).le hs.le)]
  ring

theorem scalar (hp : 0 < p) (hs : 0 < s) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    t * x^(h p) ≤ s*x + (1-h p)*(h p/s)^(1/p)*t^(normExp p) := by
  have hh := hpos hp.le
  have hk : 0 < 1-h p := by rw [h]; exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have he : h p * normExp p = 1/p := by
    unfold normExp
    rw [← mul_div_assoc,div_eq_div_iff hk.ne' hp.ne']
    unfold h
    field_simp
    ring
  let y := t*(h p/s)^h p
  have hy : 0 ≤ y := by unfold y; positivity
  have hh' := geom_mean_le_arith_mean2_weighted hh.le hk.le
    (show 0 ≤ s/h p*x by positivity) (show 0 ≤ y^normExp p by positivity) (by ring)
  have hl : (s/h p*x)^(h p)*(y^(normExp p))^(1-h p) = t*x^(h p) := by
    rw [← rpow_mul hy, show normExp p*(1-h p)=1 by rw [normExp,one_div,inv_mul_cancel₀ hk.ne'],
      rpow_one,mul_rpow (by positivity) hx]
    unfold y
    rw [show h p/s = (s/h p)⁻¹ by rw [inv_div],inv_rpow (by positivity)]
    have hu : 0 < (s/h p)^h p := by positivity
    field_simp
  have hr : y^(normExp p) = t^(normExp p)*(h p/s)^(1/p) := by
    unfold y
    rw [mul_rpow ht (by positivity),← rpow_mul (by positivity),he]
  rw [hl,hr,← mul_assoc (h p),mul_div_cancel₀ _ hh.ne'] at hh'
  linarith only [hh']

theorem charge_nonneg (hp : 0 ≤ p) (hs : 0 < s) (hN : 0 < N) : 0 ≤ charge s N p := by
  rcases hp.eq_or_lt with e|h'
  · simp [charge,← e]
  have hk : 0 < 1-h p := by rw [h]; exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hh := hpos hp
  rw [charge,ite_eq_right h'.ne']
  positivity

theorem majorant {f X : ℝ → ℝ} (hp : 0 ≤ p) (hs : 0 < s) (hN : 0 < N)
    (hs0 : p = 0 → N ≤ s) (hf : NormBound f p N) (hx : ∀ᵐ t ∂volume, 0 ≤ X t) :
    ∃ R : ℝ → ℝ, Integrable R ∧ phiZero * (∫ t, R t) ≤ charge s N p ∧
      ∀ᵐ t ∂volume, max (f t) 0 * (X t)^h p ≤ s*X t + R t := by
  rcases hp.eq_or_lt with e|h'
  · subst p
    simp only [NormBound] at hf
    refine ⟨fun _ => 0,integrable_zero ℝ ℝ volume,by simp [charge],?_⟩
    filter_upwards [hx,hf] with t ht ht'
    rw [h,add_zero,div_one,rpow_one,add_zero]
    exact mul_le_mul_of_nonneg_right (ht'.trans (hs0 rfl)) ht
  rw [NormBound,ite_eq_right h'.ne'] at hf
  let C := (1-h p)*(h p/s)^(1/p)
  have hk : 0 < 1-h p := by rw [h]; exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hh := hpos hp
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨fun t => C*(max (f t) 0)^normExp p,hf.1.const_mul C,?_,?_⟩
  · rw [integral_const_mul,mul_left_comm,← cost_id h' hs hN]
    exact mul_le_mul_of_nonneg_left hf.2 hc
  filter_upwards [hx] with t ht
  exact scalar h' hs ht (le_max_right _ _)

def X (n : ℝ → ℝ) (β w t : ℝ) :=
  n t * zeta phiZero β n t * (1+w*gauss t) / phiZero

theorem positive (hw : -1 < w) (t : ℝ) : 0 < 1+w*gauss t := by
  obtain ⟨hg,hg'⟩ := gauss_bounds t
  nlinarith

theorem endpoint_factor (hw : -1 < w) (ht : 0 ≤ n t) (hb : 0 ≤ β) (p : ℝ) :
    let u := n t / phiZero / gauss t
    max (F A B L b w θ p t) 0 * (X n β w t)^h p =
      max (Q A B L b θ t) 0 * gauss t * (u^(1+β))^h p := by
  intro u
  have hg := (gauss_bounds t).1
  have hf := phiZero_pos
  have hp := positive hw t
  have hu : 0 ≤ u := by unfold u; positivity
  have hz : zeta phiZero β n t = gauss t * u^β := by
    unfold zeta u
    rw [rpow_sub hg,rpow_one,div_rpow (div_nonneg ht hf.le) hg.le]
    ring
  have hex : X n β w t = gauss t^2 * (1+w*gauss t) * (u^(1+β)) := by
    rw [X,hz,rpow_add_of_nonneg hu (by norm_num) hb,rpow_one]
    have e : gauss t*u = n t/phiZero := mul_div_cancel₀ _ hg.ne'
    linear_combination -gauss t*u^β*(1+w*gauss t)*e
  have hh : max (F A B L b w θ p t) 0 =
      max (Q A B L b θ t) 0 * gauss t^(1-2*h p)*(1+w*gauss t)^(-h p) := by
    unfold F
    rw [max_mul_of_nonneg _ _ (by positivity),zero_mul,
        max_mul_of_nonneg _ _ (by positivity),zero_mul]
  rw [hh,hex,mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) hp.le,
    rpow_neg hp.le,rpow_sub hg,rpow_one, rpow_mul hg.le, rpow_two]
  have h1 := rpow_pos_of_pos hp (h p)
  have h2 := rpow_pos_of_pos (sq_pos_of_pos hg) (h p)
  rw [mul_comm w (gauss t)] at h1 ⊢
  field_simp [h1.ne',h2.ne']

theorem weights (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p) :
    ∃ α : ℝ, 0 ≤ α ∧ 0 ≤ 1-α ∧ α*h q + (1-α)*h p = h β := by
  have hl' : h β ≤ h q := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hu' : h p ≤ h β := one_div_le_one_div_of_le (by linarith) (by linarith)
  rcases (hu'.trans hl').eq_or_lt with e|e
  · exact ⟨0,le_rfl,by norm_num,by linarith⟩
  have he := sub_pos.mpr e
  refine ⟨(h β-h p)/(h q-h p),div_nonneg (sub_nonneg.mpr hu') he.le,
    sub_nonneg.mpr ((div_le_iff₀ he).mpr (by linarith)),?_⟩
  field_simp
  ring

theorem mix (hq : 0 ≤ q) (hp : 0 ≤ p) (hw : -1 < w) (ht : 0 ≤ n t) (hb : 0 ≤ β) {α : ℝ}
    (ha : 0 ≤ α) (ha' : 0 ≤ 1-α) (he : α*h q + (1-α)*h p = h β) :
    n t * Q A B L b θ t / phiZero ≤
      α * (max (F A B L b w θ q t) 0 * (X n β w t)^h q) +
      (1-α) * (max (F A B L b w θ p t) 0 * (X n β w t)^h p) := by
  rw [endpoint_factor hw ht hb q,endpoint_factor hw ht hb p]
  let u := n t / phiZero / gauss t
  have hg := (gauss_bounds t).1
  have hf := phiZero_pos
  have hu : 0 ≤ u := by unfold u; positivity
  let v := u^(1+β)
  have hv : 0 ≤ v := rpow_nonneg hu _
  have hle := geom_mean_le_arith_mean2_weighted ha ha' (rpow_nonneg hv (h q))
    (rpow_nonneg hv (h p)) (by ring)
  have eq : v^(h β) = u := by
    unfold v h
    rw [← rpow_mul hu,mul_one_div_cancel (by linarith : 1+β ≠ 0),rpow_one]
  rw [← rpow_mul hv,← rpow_mul hv,← rpow_add_of_nonneg hv (mul_nonneg (hpos hq).le ha) (mul_nonneg (hpos hp).le ha'),mul_comm (h q),mul_comm (h p),he,eq] at hle
  let C := max (Q A B L b θ t) 0
  have hC : 0 ≤ C := le_max_right _ _
  calc
    _ ≤ n t * C / phiZero :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ht) hf.le
    _ = C * gauss t * u := by unfold u; field_simp
    _ ≤ C * gauss t * (α*v^h q+(1-α)*v^h p) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by unfold C v u; ring

theorem grid {m : ℝ} (hL : 0 < L) (hb : 0 < b) (hb' : b < 1)
    (hm : L*(1-b)*m^2 ≤ D A B) :
    ∃ i : ℤ, -112 ≤ i ∧ i ≤ 112 ∧
      L*b*(m-(i:ℝ)*step A B L b)^2 ≤ allowance A B b := by
  have hd : 0 < D A B := by unfold D; linarith [le_max_right A 0,le_max_right B 0]
  have hc := sub_pos.mpr hb'
  let δ := step A B L b
  have hδ : 0 < δ := by unfold δ step rad; positivity
  have e : L*b*(1-b)*(112*δ)^2 = D A B := by
    unfold δ step rad
    rw [show 112*(√(D A B / L)/(112*√(b*(1-b)))) = √(D A B/L)/√(b*(1-b)) by field_simp, div_pow,
        Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  have h : |m| ≤ 112*δ := by
    have h1 := (mul_le_of_le_one_left (by positivity : 0 ≤ L*(1-b)*m^2) hb'.le).trans hm
    have h2 : m^2 ≤ (112*δ)^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < L*b*(1-b) by positivity)
      linarith only [h1,e]
    nlinarith [sq_abs m,abs_nonneg m]
  have hs := abs_le.mp h
  let i : ℤ := ⌊m/δ+1/2⌋
  have hm' : (-112:ℝ) ≤ m/δ := (le_div_iff₀ hδ).mpr (by linarith [hs.1])
  have hm'' : m/δ ≤ (112:ℝ) := (div_le_iff₀ hδ).mpr hs.2
  have hl : -112 ≤ i := Int.le_floor.mpr (by norm_num; linarith)
  have hu : i < 113 := Int.floor_lt.mpr (by norm_num; linarith)
  refine ⟨i,hl,by omega,?_⟩
  have hm₁ : (i:ℝ) - 1/2 ≤ m/δ := by
    have hv : (i:ℝ) ≤ m/δ+1/2 := Int.floor_le _
    linarith
  have hm₂ : m/δ ≤ (i:ℝ) + 1/2 := by
    have hv : m/δ+1/2 < (i:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  have hsq : (m-(i:ℝ)*δ)^2 ≤ (δ/2)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by positivity : 0 < δ/2)]
    exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hδ).mp hm₁], by linarith [(div_le_iff₀ hδ).mp hm₂]⟩
  refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ L*b)).trans ?_
  rw [allowance,le_div_iff₀ (by positivity)]
  linarith only [e]

def lhs (n : ℝ → ℝ) (A B L b : ℝ) :=
  1-L*(avg n (fun t => t^2)-b*(avg n id)^2) + A*avg n gauss +
    B*avg n (fun t => t^2*gauss t)
def tilt (n : ℝ → ℝ) (β w : ℝ) :=
  avg n (zeta phiZero β n) + w*avg n (fun t => zeta phiZero β n t*gauss t)

theorem cap (t : ℝ) : t^2*gauss t ≤ 74/100 := by
  have hh := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have he : 2/exp 1 ≤ (74:ℝ)/100 := (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  refine le_trans ?_ he
  rw [gauss,neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (t^2/2-1)) (exp_pos 1).le
  rw [← exp_add,sub_add_cancel] at h
  linarith only [h]

theorem aux_integrals (hn : Density n) (h₂ : Integrable (fun t => n t*t^2)) :
    Integrable (fun t => n t*gauss t) ∧ Integrable (fun t => n t*(t^2*gauss t)) := by
  have h : ∀ᵐ t ∂volume, ‖gauss t‖ ≤ (1:ℝ) := Eventually.of_forall fun t => by
    rw [norm_eq_abs,abs_of_pos (gauss_bounds t).1]
    exact (gauss_bounds t).2
  exact ⟨hn.integrable.mul_bdd gauss_meas h,by
    simp only [← mul_assoc]
    exact h₂.mul_bdd gauss_meas h⟩

theorem loc (hn : Density n) (h₂ : Integrable (fun t => n t*t^2))
    (hL : 0 < L) (hl : 0 < lhs n A B L b) :
    L*(1-b)*(avg n id)^2 ≤ D A B := by
  obtain ⟨h₁,h₃⟩ := aux_integrals hn h₂
  have hg : A * avg n gauss ≤ max A 0 := by
    have h : 0 ≤ avg n gauss := avg_nonneg hn
      (Eventually.of_forall fun t => (gauss_bounds t).1.le)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) h).trans
      (mul_le_of_le_one_right (le_max_right _ _) (SHEUnified.Group24.R7Support.avg_cap hn
        (fun t => ⟨(gauss_bounds t).1.le,(gauss_bounds t).2⟩)))
  have ht : B * avg n (fun t => t^2*gauss t) ≤ 74/100 * max B 0 := by
    have h : 0 ≤ avg n (fun t => t^2*gauss t) := avg_nonneg hn
      (Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (gauss_bounds t).1.le)
    have hu : avg n (fun t => t^2*gauss t) ≤ 74/100 := by
      have hh : (∫ t, n t*(t^2*gauss t)) ≤ ∫ t, n t*((74:ℝ)/100) := integral_mono_ae h₃
        (hn.integrable.mul_const _) (hn.nonneg.mono fun t hs => mul_le_mul_of_nonneg_left (cap t) hs)
      rw [integral_mul_const,hn.mass,one_mul] at hh
      exact hh
    refine (mul_le_mul_of_nonneg_right (le_max_left B 0) h).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hu (le_max_right _ _)
  have hw := mul_nonneg hL.le (width_nonneg hn h₂)
  unfold width at hw
  unfold D
  unfold lhs at hl
  linarith only [hg,ht,hw,hl]

theorem intQ (hn : Density n) (h₂ : Integrable (fun t => n t*t^2)) (A B L b θ : ℝ) :
    Integrable (fun t => n t * Q A B L b θ t) ∧
    (∫ t, n t * Q A B L b θ t) = lhs n A B L b - L*b*(avg n id-θ)^2 := by
  obtain ⟨hg,ht⟩ := aux_integrals hn h₂
  have h₁ := SHEUnified.Group24.R7Powers.first_integrable hn h₂
  have e : (fun t => n t * Q A B L b θ t) = fun t =>
      (1-L*b*θ^2)*n t - L*(n t*t^2) + (2*L*b*θ)*(n t*t) +
        A*(n t*gauss t)+B*(n t*(t^2*gauss t)) := by funext t; unfold Q; ring
  rw [e]
  have h0 := hn.integrable.const_mul (1-L*b*θ^2)
  have h1 := h₂.const_mul L
  have h2 := h₁.const_mul (2*L*b*θ)
  have h3 := hg.const_mul A
  have h4 := ht.const_mul B
  refine ⟨((((h0.sub h1).add h2).add h3).add h4),?_⟩
  have h := integral_add' (((h0.sub h1).add h2).add h3) h4
  rw [integral_add' ((h0.sub h1).add h2) h3,
      integral_add' (h0.sub h1) h2,integral_sub' h0 h1] at h
  simp only [Pi.add_apply,Pi.sub_apply] at h
  rw [h]
  simp only [integral_const_mul, hn.mass,lhs,avg,id_eq]
  ring

theorem intX (hn : Density n) (hw : -1 < w) (hb : 0 ≤ β) (hp : β ≤ 1/2) :
    Integrable (X n β w) ∧ (∀ᵐ t ∂volume, 0 ≤ X n β w t) ∧
      phiZero * (∫ t, X n β w t) = tilt n β w := by
  have hz := zeta_moments phiZero_pos hn hb hp
  have hg : Integrable (fun t => n t*(zeta phiZero β n t * gauss t)) := by
    simp only [← mul_assoc]
    refine hz.first.mul_bdd gauss_meas (c := 1) ?_
    exact Eventually.of_forall fun t => by
      rw [norm_eq_abs,abs_of_pos (gauss_bounds t).1]
      exact (gauss_bounds t).2
  have e : X n β w = fun t =>
    (n t*zeta phiZero β n t + w*(n t*(zeta phiZero β n t*gauss t)))/phiZero := by
    funext t; unfold X; ring
  refine ⟨by rw [e]; exact (hz.first.add (hg.const_mul w)).div_const _,?_,?_⟩
  · filter_upwards [hn.nonneg,hz.pos] with t ht ht'
    exact div_nonneg (mul_nonneg (mul_nonneg ht ht') (positive hw t).le) phiZero_pos.le
  rw [e,integral_div,mul_div_cancel₀ _ phiZero_pos.ne',integral_add hz.first (hg.const_mul w),
    integral_const_mul]
  rfl

theorem cert_shift (hn : Density n) (h₂ : Integrable (fun t => n t*t^2))
    (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p) (hp : p ≤ 1/2) (hp' : 0 < p)
    (hb : 0 ≤ b) (hb' : b < 1) (hw : -1 < w) (hL : 0 < L)
    {Nq Np eq ep : ℝ} (Hq : Endpoint A B L b w q Nq eq) (Hp : Endpoint A B L b w p Np ep)
    (hs : 0 < s) (hs0 : q = 0 → Nq ≤ s) :
    lhs n A B L b ≤ max eq ep + s*tilt n β w + max (charge s Nq q) (charge s Np p) := by
  obtain ⟨hi,hx,hv⟩ := intX hn hw (hq.trans hl) (hu.trans hp)
  have hφ := phiZero_pos
  have he0 := Hq.nonneg.trans (le_max_left eq ep)
  rcases le_or_gt (lhs n A B L b) 0 with he|he
  · have hc := (charge_nonneg hq hs Hq.pos).trans (le_max_left _ (charge s Np p))
    have ht : 0 ≤ tilt n β w := hv ▸ mul_nonneg hφ.le (integral_nonneg_of_ae hx)
    exact he.trans (add_nonneg (add_nonneg he0 (mul_nonneg hs.le ht)) hc)
  have choose_shift : ∃ θ, admissible A B L b q θ ∧ admissible A B L b p θ ∧
      L*b*(avg n id-θ)^2 ≤ max eq ep := by
    rcases hb.eq_or_lt with e|hb
    · exact ⟨0,by simp [admissible,← e],by simp [admissible,← e],by simpa [← e] using he0⟩
    obtain ⟨i,hi',hi'',hd⟩ := grid hL hb hb' (loc hn h₂ hL he)
    refine ⟨(i:ℝ) * step A B L b,?_,?_,hd.trans ((Hp.gap (mul_pos hb hp')).trans (le_max_right _ _))⟩
    · rw [admissible,ite_eq_right hb.ne']
      split
      · trivial
      · exact ⟨i,hi',hi'',rfl⟩
    · rw [admissible,ite_eq_right hb.ne',ite_eq_right hp'.ne']
      exact ⟨i,hi',hi'',rfl⟩
  obtain ⟨θ,hθ,hθ',hgap⟩ := choose_shift
  obtain ⟨α,ha,ha',hwgt⟩ := weights hq hl hu
  obtain ⟨R,hR,hr,hr'⟩ := majorant hq hs Hq.pos hs0 (Hq.bounds θ hθ) hx
  obtain ⟨V,hV,huv,huv'⟩ := majorant hp'.le hs Hp.pos
    (fun e => False.elim (hp'.ne' e)) (Hp.bounds θ hθ') hx
  obtain ⟨hQ,hQ'⟩ := intQ hn h₂ A B L b θ
  have hx' := hi.const_mul s
  have h1 := hR.const_mul α
  have h2 := hV.const_mul (1-α)
  have h : (∫ t, n t * Q A B L b θ t / phiZero) ≤
      ∫ t, s*X n β w t + α*R t + (1-α)*V t := by
    refine integral_mono_ae (hQ.div_const _) ((hx'.add h1).add h2) ?_
    filter_upwards [hn.nonneg,hr',huv'] with t ht ht' ht''
    have h₁ := mix (A := A) (B := B) (L := L) (b := b) (θ := θ)
      hq hp'.le hw ht (hq.trans hl) ha ha' hwgt
    refine h₁.trans ?_
    linarith only [mul_le_mul_of_nonneg_left ht' ha, mul_le_mul_of_nonneg_left ht'' ha']
  have hsum := integral_add' (hx'.add h1) h2
  rw [integral_add' hx' h1] at hsum
  simp only [Pi.add_apply] at hsum
  rw [integral_div,hQ',hsum,integral_const_mul,integral_const_mul,integral_const_mul,
    div_le_iff₀ hφ] at h
  have hq' := mul_le_mul_of_nonneg_left (hr.trans (le_max_left _ (charge s Np p))) ha
  have hp'' := mul_le_mul_of_nonneg_left (huv.trans (le_max_right (charge s Nq q) _)) ha'
  rw [← hv]
  linarith only [h,hgap,hq',hp'']

end SHEUnified.Group24.R7Shift
end
