import Unified.Theory05.Certificate
import Unified.Theory02.PiBound
import Unified.Theory07.Weights

/- Generalization of the ordinary 710c9d1 Theory05 proofs.
   All natural endpoints are allowed. Scalar comparison is weak on both branches. -/
noncomputable section
namespace Theory05.Universal
open Real MeasureTheory
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def general_hAt (i : ℕ) := 1/(1+(i:ℝ)/1000)

theorem general_exponent_eq (i : ℕ) (hj : 0 < i) :
    exponent i = 1/(1-general_hAt i) := by
  let j := (i:ℝ)
  have hj' : 0 < j := by unfold j; exact_mod_cast hj
  unfold exponent general_hAt
  push_cast
  change (1000+j)/j = 1/(1-1/(1+j/1000))
  have hn : 0 < 1-1/(1+j/1000) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [div_eq_div_iff hj'.ne' hn.ne']
  field_simp
  ring

theorem general_integrated_pair {p s f g z x xs} (h : Checks p s f z (x::xs))
    (h' : Checks p (-s) g z (x::xs)) (hm : mesh x xs)
    (i : ℕ) (hj : 0 < i) (d m : ℕ)
    (hs : -(m:ℤ) ≤ s ∧ s ≤ m)
    {w : ℕ → ℕ} (hw : ∀ k ≤ 8192, meets i k (w k)) :
    let b := bits (peak d m ((x::xs).map Sample.q))
    let A := unitAt d * 2^b
    let S := reflected ((shifts m).map (total d b w (x::xs)))
    (∫ t in x.t..(xs.getLastD x).t, density f i A t) +
    (∫ t in x.t..(xs.getLastD x).t, density g i A t) ≤ (S:ℝ)/2^53 := by
  intro b A S
  have hn : -(m:ℤ) ≤ -s ∧ -s ≤ m := by omega
  refine (add_le_add (integrated_side h hm hj d hs hw)
    (integrated_side h' hm hj d hn hw)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast reflected_bound hs (total d b w (x::xs))) (by positivity)

theorem general_norm_of_table {p w x xs} (hw : -1 < w) (i : ℕ)
    (hj : 0 < i)
    (hc : ∀ a ∈ x::xs, Inputs p (general_hAt i) w a)
    (hm : mesh x xs) (hx : x.t = 0) (hr : Cutoff p (xs.getLastD x).t)
    (d m : ℕ) {s : ℤ} (hs : -(m:ℤ) ≤ s ∧ s ≤ m)
    {f : ℕ → ℕ} (hf : ∀ k ≤ 8192, meets i k (f k))
    {N φ φhi : ℝ} (hn : 0 < N) (hp : 0 ≤ φ) (hh : φ ≤ φhi)
    (ht : let b := bits (peak d m ((x::xs).map Sample.q))
          scalar i (unitAt d * 2^b) N φhi
            (reflected ((shifts m).map (total d b f (x::xs))))) :
    normValue (target p (general_hAt i) w s) i φ ≤ N := by
  let b := bits (peak d m ((x::xs).map Sample.q))
  have ha : 0 < unitAt d * 2^b := mul_pos (unit_pos d) (by positivity)
  apply scalar_bound _ hj ha hn hp hh ht
  rw [split_integral hr hw _ _ hj]
  have h := general_integrated_pair (original_checks hw hc s) (original_checks hw hc (-s)) hm i hj d m hs hf
  dsimp only at h
  rw [hx] at h
  exact h

def general_used (i : ℕ) (p : Params) := if i = 0 then reduced p else p
def general_radius (i : ℕ) (p : Params) :=
  if 0 < p.b ∧ 0 < i then (112:ℕ) else 0

theorem general_entry (i : ℕ) (p : Params) {w : ℝ} (hw : -1 < w)
    {x : Sample} {xs : List Sample} (hc : ∀ a ∈ x::xs, Inputs (general_used i p) (general_hAt i) w a)
    (hm : mesh x xs) (hx : x.t = 0) (hr : Cutoff p (xs.getLastD x).t)
    (d : ℕ) (f : ℕ → ℕ) (hf : 0 < i →
      ∀ k ≤ 8192, meets i k (f k))
    {N φ φhi A : ℝ} {S : ℕ} (hn : 0 < N) (hp : 0 ≤ φ) (hh : φ ≤ φhi)
    (ho : operand i d (general_radius i p) (x::xs) f A S)
    (ht : scalar i A N φhi S) :
    if i = 0 then
      ∀ θ t : ℝ, max 0 (F p θ t (factor (general_hAt i) w t) (gauss t)) ≤ N
    else
      ∀ s : ℤ, -(general_radius i p:ℤ) ≤ s ∧ s ≤ general_radius i p →
        Integrable (fun t => (max 0 (target p (general_hAt i) w s t)) ^ exponent i) volume ∧
        normValue (target p (general_hAt i) w s) i φ ≤ N := by
  let m := general_radius i p
  let V := peak d m ((x::xs).map Sample.q)
  unfold operand at ho
  dsimp only at ho
  split
  · next hj =>
      rw [ite_eq_left (by rw [hj,zero_mul])] at ho
      have hN : A ≤ N := by simpa [scalar,ho.2] using ht
      rw [ho.1] at hN
      simp only [general_used,ite_eq_left hj] at hc
      intro θ t
      rcases le_total (xs.getLastD x).t |t| with h|h
      · exact max_le hn.le ((exterior hr _ _ _ _ h).trans hn.le)
      have he := zero_endpoint p θ t (factor (general_hAt i) w t) (gauss t) hr.lam.le hr.b0 (exp_pos _).le
      rw [original] at he
      have hs := table_sup hw hc hm hx d m (s := 0) (by omega) h
      simp only [target,reduced] at hs
      apply (max_le_max (le_refl (0:ℝ)) he).trans
      exact hs.trans hN
  · next hj =>
      have hj' := Nat.pos_of_ne_zero hj
      simp only [general_used,hj,↓reduceIte] at hc
      intro s hs
      refine ⟨power_integrable hr hw _ _ hj',?_⟩
      by_cases hv : V = 0
      · have hz (t : ℝ) : target p (general_hAt i) w s t ≤ 0 := by
          rcases le_total (xs.getLastD x).t |t| with h|h
          · exact exterior hr _ _ _ _ h
          have he := table_sup hw hc hm hx d m hs h
          change max 0 _ ≤ unitAt d * (V:ℝ) at he
          rw [hv,Nat.cast_zero,mul_zero] at he
          exact (le_max_right ..).trans he
        have hq := zero_lt_one.trans_le (exponent_ge hj')
        simp [normValue, max_eq_left (hz _), Real.zero_rpow hq.ne',
          Real.zero_rpow (inv_pos.mpr hq).ne',hn.le]
      · rw [ite_eq_right (mul_ne_zero hj hv)] at ho
        rw [ho.1,ho.2] at ht
        exact general_norm_of_table hw i hj' hc hm hx hr d m hs (hf hj') hn hp hh ht

open Fixed Table

def general_gridStep (i : ℕ) (p : Params) :=
  if 0 < p.b ∧ 0 < i then
    sqrt (D p/(p.lam*p.b*(1-p.b)))/112 else 0

def general_row (i : ℕ) (w : ℝ) (q : Coeff) (r R : ℕ → Fields) (k : ℕ) :=
  sample q (r k) (R k) (general_hAt i) w ((k:ℝ)/128)

private theorem general_grid_mesh (a : ℕ → Sample) (ha : ∀ k, (a k).t = (k:ℝ)/128) (k n : ℕ) :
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

theorem general_angular_bound (i : ℕ) (x : Table.Angle)
    (hk : x.j = i) (p : Params) {w : ℝ} (hw : -1 < w)
    (hl : 0 < p.lam) (hb : 0 ≤ p.b) (hb' : p.b < 1) (hρ : p.rho = general_gridStep i p)
    (n : ℕ) (he : 128*sqrt (D p/(p.lam*(1-p.b))) ≤ n)
    (q : Coeff) (r R : ℕ → Fields) (hq : compatible q (general_used i p))
    (hr : ∀ k ≤ n, base (r k) (general_hAt i) w ((k:ℝ)/128))
    (hR : ∀ k ≤ n, ∀ t : ℝ, |t-(k:ℝ)/128| ≤ 1/128 → full (R k) (general_hAt i) w t)
    (f : ℕ → ℕ) (hf : 0 < x.j → ∀ k ≤ 8192, meets x.j k (f k))
    (ho : result x (general_radius i p) (((List.range (n+1)).map (general_row i w q r R)).map Sample.q) f)
    {φhi : ℝ} (hs : scalar x.j ((x.a:ℝ)/x.ad) ((x.n:ℝ)/x.nd) φhi x.s)
    (hn0 : 0 < (x.n:ℝ)/x.nd) (hφ' : Unified.Theory07.phiZero ≤ φhi) :
    if x.j = 0 then
      ∀ θ t : ℝ, max 0 (F p θ t (gauss t^(1-2*general_hAt i)*(1+w*gauss t)^(-general_hAt i)) (gauss t)) ≤
        (x.n:ℝ)/x.nd
    else
      ∀ s : ℤ, -(general_radius i p:ℤ) ≤ s ∧ s ≤ general_radius i p →
        let G := fun t => F p (s*general_gridStep i p) t
          (gauss t^(1-2*general_hAt i)*(1+w*gauss t)^(-general_hAt i)) (gauss t)
        Integrable (fun t => (max 0 (G t)) ^ exponent x.j) volume ∧
        normValue G x.j Unified.Theory07.phiZero ≤ (x.n:ℝ)/x.nd := by
  let a := general_row i w q r R
  let xs := (List.range' 1 n).map a
  have hg := general_grid_mesh a (fun _ => rfl) 0 n
  have head : (a 0).t = 0 := by change ((0:ℕ):ℝ)/128 = 0; norm_num
  have last : (xs.getLastD (a 0)).t = (n:ℝ)/128 := by simpa only [Nat.zero_add] using hg.2
  have hc : Cutoff p (xs.getLastD (a 0)).t := last.symm ▸ cutoff_of_count hl hb hb' he
  have rows : (List.range (n+1)).map a = a 0::xs := by
    rw [List.range_eq_range',List.range'_succ,List.map_cons]
  have H : ∀ z ∈ a 0::xs, Inputs (general_used i p) (general_hAt i) w z := by
    rw [← rows]
    intro z hz
    obtain ⟨k,hm,rfl⟩ := List.mem_map.mp hz
    have hn := Nat.le_of_lt_succ (List.mem_range.mp hm)
    exact sample_inputs hq (hr k hn) (hR k hn)
  have hj : x.j = i := hk
  have ho' := operand_real ho
  have hs' := hs
  rw [show general_row i w q r R = a by rfl,rows,hj] at ho'
  rw [hj] at hs' hf ⊢
  have hen := general_entry i p hw H hg.1 head hc _ f hf hn0 Unified.Theory07.phiZero_pos.le hφ' ho' hs'
  split
  · next h =>
      rw [ite_eq_left h] at hen
      intro θ t
      rw [← factor_eq hw]
      exact hen θ t
  · next h =>
      rw [ite_eq_right h] at hen
      intro s hs0
      have heq : target p (general_hAt i) w s = fun t => F p (s*general_gridStep i p) t
          (gauss t^(1-2*general_hAt i)*(1+w*gauss t)^(-general_hAt i)) (gauss t) := by
        funext t
        unfold target
        rw [hρ,factor_eq hw]
      have hz := hen s hs0
      rw [heq] at hz
      exact hz


theorem fixed_phi :
    Unified.Theory07.phiZero ≤ (Table.phi:ℝ)/2^224 := by
  have hb := Unified.Theory02.Radical.bounds.1
  have hs := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤
    (Unified.Theory02.Radical.bot:ℝ) / Unified.Theory02.Radical.den) hb 2
  rw [Real.sq_sqrt Real.pi_pos.le] at hs
  have hp : (0:ℝ) < Table.phi := by norm_num [Table.phi]
  rw [Unified.Theory07.phiZero,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← div_le_iff₀' hp]
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  norm_num [Table.phi,Unified.Theory02.Radical.bot,Unified.Theory02.Radical.den]

#print axioms fixed_phi
#print axioms general_angular_bound
end Theory05.Universal

