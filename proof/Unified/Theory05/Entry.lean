import Unified.Theory05.Scalar

noncomputable section
namespace Theory05
open Real MeasureTheory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def reduced (p : Params) : Params := {p with lam := p.lam*(1-p.b), rho := 0}
def used (i : Fin 2426) (p : Params) := if (keyAtIndex i).1 = 0 then reduced p else p
def radius (i : Fin 2426) (p : Params) :=
  if 0 < p.b ∧ 0 < (keyAtIndex i).1 then (112:ℕ) else 0

def operand (j d m : ℕ) (xs : List Sample) (f : ℕ → ℕ) (A : ℝ) (S : ℕ) :=
  let V := peak d m (xs.map Sample.q)
  let b := bits V
  if j*V = 0 then A = unitAt d * V ∧ S = 0
  else A = unitAt d * 2^b ∧ S = reflected ((shifts m).map (total d b f xs))

theorem table_sup {p w h x xs} (hw : -1 < w)
    (hc : ∀ a ∈ x::xs, Inputs p h w a) (hm : mesh x xs) (hx : x.t = 0)
    (d m : ℕ) {s : ℤ} (hs : -(m:ℤ) ≤ s ∧ s ≤ m) {t : ℝ} (ht : |t| ≤ (xs.getLastD x).t) :
    max 0 (target p h w s t) ≤ unitAt d * peak d m ((x::xs).map Sample.q) := by
  have H (r : ℤ) (hr : -(m:ℤ) ≤ r ∧ r ≤ m) :
      ∀ a ∈ x::xs, cap d r a ≤ unitAt d * peak d m ((x::xs).map Sample.q) := by
    intro a ha
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (peak_bound (d := d) (List.mem_map_of_mem (f := Sample.q) ha) hr)) (unit_pos d).le
  rcases le_total 0 t with hp|hn
  · exact continuous_sup (original_checks hw hc s) hm d (H s hs) t
      ⟨hx.trans_le hp, (le_abs_self t).trans ht⟩
  · rw [← neg_neg t, ← mirror]
    exact continuous_sup (original_checks hw hc (-s)) hm d (H (-s) (by omega)) (-t)
      ⟨hx.trans_le (neg_nonneg.mpr hn),(neg_le_abs t).trans ht⟩

theorem power_integrable {p R w} (hr : Cutoff p R) (hw : -1 < w) (h : ℝ) (s : ℤ)
    {j : ℕ} (hj : 0 < j) :
    Integrable (fun t => (max 0 (target p h w s t)) ^ exponent j) volume := by
  have hp := zero_lt_one.trans_le (exponent_ge hj)
  have ht : Continuous (target p h w s) :=
    continuous_iff_continuousAt.mpr fun t => (dtarget hw p h s t).continuousAt
  have hc : Continuous (fun t => (max 0 (target p h w s t)) ^ exponent j) :=
    (continuous_const.max ht).rpow_const fun _ => Or.inr hp.le
  apply (hc.integrableOn_Icc (a := -R) (b := R)).integrable_of_forall_notMem_eq_zero
  intro t ht'
  have hR : R ≤ |t| := le_of_not_ge fun hle => ht' (abs_le.mp hle)
  have hn : target p h w s t ≤ 0 := exterior hr _ _ _ _ hR
  simp only [max_eq_left hn,Real.zero_rpow hp.ne']

/-- The analytic conclusion for every admissible shift of an original table index.
The zero endpoint uses a reduced penalty internally but allows all real shifts. -/
theorem entry (i : Fin 2426) (p : Params) {w : ℝ} (hw : -1 < w)
    {x : Sample} {xs : List Sample} (hc : ∀ a ∈ x::xs, Inputs (used i p) (hAt i) w a)
    (hm : mesh x xs) (hx : x.t = 0) (hr : Cutoff p (xs.getLastD x).t)
    (d : ℕ) (f : ℕ → ℕ) (hf : 0 < (keyAtIndex i).1 →
      ∀ k ≤ 8192, meets (keyAtIndex i).1 k (f k))
    {N φ φhi A : ℝ} {S : ℕ} (hn : 0 < N) (hp : 0 ≤ φ) (hh : φ ≤ φhi)
    (ho : operand (keyAtIndex i).1 d (radius i p) (x::xs) f A S)
    (ht : scalar (keyAtIndex i).1 A N φhi S) :
    if (keyAtIndex i).1 = 0 then
      ∀ θ t : ℝ, max 0 (F p θ t (factor (hAt i) w t) (gauss t)) ≤ N
    else
      ∀ s : ℤ, -(radius i p:ℤ) ≤ s ∧ s ≤ radius i p →
        Integrable (fun t => (max 0 (target p (hAt i) w s t)) ^ exponent (keyAtIndex i).1) volume ∧
        normValue (target p (hAt i) w s) (keyAtIndex i).1 φ ≤ N := by
  let m := radius i p
  let V := peak d m ((x::xs).map Sample.q)
  unfold operand at ho
  dsimp only at ho
  split
  · next hj =>
      rw [ite_eq_left (by rw [hj,zero_mul])] at ho
      have hN : A ≤ N := by simpa [scalar,ho.2] using ht
      rw [ho.1] at hN
      simp only [used,hj,↓reduceIte] at hc
      intro θ t
      rcases le_total (xs.getLastD x).t |t| with h|h
      · exact max_le hn.le ((exterior hr _ _ _ _ h).trans hn.le)
      have he := zero_endpoint p θ t (factor (hAt i) w t) (gauss t) hr.lam.le hr.b0 (exp_pos _).le
      rw [original] at he
      have hs := table_sup hw hc hm hx d m (s := 0) (by omega) h
      exact (max_le_max le_rfl he).trans (hs.trans hN)
  · next hj =>
      have hj' := Nat.pos_of_ne_zero hj
      simp only [used,hj,↓reduceIte] at hc
      intro s hs
      refine ⟨power_integrable hr hw _ _ hj',?_⟩
      by_cases hv : V = 0
      · have hz (t : ℝ) : target p (hAt i) w s t ≤ 0 := by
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
        exact norm_of_table hw i hj' hc hm hx hr d m hs (hf hj') hn hp hh ht

#print axioms entry
end Theory05
