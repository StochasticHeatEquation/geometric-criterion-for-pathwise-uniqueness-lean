import Unified.Theory05.Table

noncomputable section
namespace Theory05.Table
open Real MeasureTheory Fixed
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def gridStep (i : Fin 2426) (p : Params) :=
  if 0 < p.b ∧ 0 < (keyAtIndex i).1 then
    sqrt (D p/(p.lam*p.b*(1-p.b)))/112 else 0

def row (i : Fin 2426) (w : ℝ) (q : Coeff) (r R : ℕ → Fields) (k : ℕ) :=
  sample q (r k) (R k) (hAt i) w ((k:ℝ)/128)

private theorem grid_mesh (a : ℕ → Sample) (ha : ∀ k, (a k).t = (k:ℝ)/128) (k n : ℕ) :
    mesh (a k) ((List.range' (k+1) n).map a) ∧
    (((List.range' (k+1) n).map a).getLastD (a k)).t = ((k+n:ℕ):ℝ)/128 := by
  induction n generalizing k with
  | zero => simp [mesh,ha]
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.getLastD_cons,mesh]
    have h := ih (k+1)
    refine ⟨⟨?_,h.1⟩,?_⟩
    · rw [ha,ha]
      push_cast
      ring
    · rw [h.2,show k+1+n=k+n.succ by omega]

theorem cutoff_of_count {p : Params} (hl : 0 < p.lam)
    (hb : 0 ≤ p.b) (hb' : p.b < 1) {n : ℕ}
    (he : 128*sqrt (D p/(p.lam*(1-p.b))) ≤ n) : Cutoff p ((n:ℝ)/128) := by
  have hd : 0 ≤ D p := by unfold D; positivity
  have hc : 0 < p.lam*(1-p.b) := mul_pos hl (sub_pos.mpr hb')
  have hu : sqrt (D p/(p.lam*(1-p.b))) ≤ (n:ℝ)/128 := by linarith
  have hv := pow_le_pow_left₀ (sqrt_nonneg _) hu 2
  rw [sq_sqrt (div_nonneg hd hc.le), div_le_iff₀ hc,mul_comm] at hv
  exact ⟨by positivity,hl,hb,hb',hv⟩

/-- The original integer input tests imply the analytic estimates, conditional on
the interval fields and the upper normalization bound. The family is checked at
the original index. No coverage or joint instantiation is assumed here. -/
theorem angular_bound (i : Fin 2426) (x : Angle)
    (hk : (x.j,x.family) = keyAtIndex i) (p : Params) {w : ℝ} (hw : -1 < w)
    (hl : 0 < p.lam) (hb : 0 ≤ p.b) (hb' : p.b < 1) (hρ : p.rho = gridStep i p)
    (n : ℕ) (he : 128*sqrt (D p/(p.lam*(1-p.b))) ≤ n)
    (q : Coeff) (r R : ℕ → Fields) (hq : compatible q (used i p))
    (hr : ∀ k ≤ n, base (r k) (hAt i) w ((k:ℝ)/128))
    (hR : ∀ k ≤ n, ∀ t : ℝ, |t-(k:ℝ)/128| ≤ 1/128 → full (R k) (hAt i) w t)
    (f : ℕ → ℕ) (hf : 0 < x.j → ∀ k ≤ 8192, meets x.j k (f k))
    (ho : result x (radius i p) (((List.range (n+1)).map (row i w q r R)).map Sample.q) f)
    (hs : Scalar x) {φ : ℝ} (hφ : 0 ≤ φ) (hφ' : φ ≤ (phi:ℝ)/2^224) :
    if x.j = 0 then
      ∀ θ t : ℝ, max 0 (F p θ t (gauss t^(1-2*hAt i)*(1+w*gauss t)^(-hAt i)) (gauss t)) ≤
        (x.n:ℝ)/x.nd
    else
      ∀ s : ℤ, -(radius i p:ℤ) ≤ s ∧ s ≤ radius i p →
        let G := fun t => F p (s*gridStep i p) t
          (gauss t^(1-2*hAt i)*(1+w*gauss t)^(-hAt i)) (gauss t)
        Integrable (fun t => (max 0 (G t)) ^ exponent x.j) volume ∧
        normValue G x.j φ ≤ (x.n:ℝ)/x.nd := by
  let a := row i w q r R
  let xs := (List.range' 1 n).map a
  have hg := grid_mesh a (fun _ => rfl) 0 n
  have head : (a 0).t = 0 := by change ((0:ℕ):ℝ)/128 = 0; norm_num
  have last : (xs.getLastD (a 0)).t = (n:ℝ)/128 := by simpa only [Nat.zero_add] using hg.2
  have hc : Cutoff p (xs.getLastD (a 0)).t := last.symm ▸ cutoff_of_count hl hb hb' he
  have rows : (List.range (n+1)).map a = a 0::xs := by
    rw [List.range_eq_range',List.range'_succ,List.map_cons]
  have H : ∀ z ∈ a 0::xs, Inputs (used i p) (hAt i) w z := by
    rw [← rows]
    intro z hz
    obtain ⟨k,hm,rfl⟩ := List.mem_map.mp hz
    have hn := Nat.le_of_lt_succ (List.mem_range.mp hm)
    exact sample_inputs hq (hr k hn) (hR k hn)
  have hj : x.j = (keyAtIndex i).1 := congrArg Prod.fst hk
  have ho' := operand_real ho
  have hs' := scalar_real hs
  rw [show row i w q r R = a by rfl,rows,hj] at ho'
  rw [hj] at hs' hf ⊢
  have hn : 0 < (x.n:ℝ)/x.nd := div_pos (by exact_mod_cast hs.2.1) (by exact_mod_cast hs.2.2.1)
  have hen := entry i p hw H hg.1 head hc _ f hf hn hφ hφ' ho' hs'
  split
  · next h =>
      rw [ite_eq_left h] at hen
      intro θ t
      rw [← factor_eq hw]
      exact hen θ t
  · next h =>
      rw [ite_eq_right h] at hen
      intro s hs0
      have heq : target p (hAt i) w s = fun t => F p (s*gridStep i p) t
          (gauss t^(1-2*hAt i)*(1+w*gauss t)^(-hAt i)) (gauss t) := by
        funext t
        unfold target
        rw [hρ,factor_eq hw]
      have hz := hen s hs0
      rw [heq] at hz
      exact hz

#print axioms angular_bound
end Theory05.Table
