import Unified.Theory05.Sums

noncomputable section
namespace Theory05
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def bits (n : ℕ) := if n = 0 then 0 else n.log2+1

theorem peak_scale (n : ℕ) : n ≤ 2^bits n := by
  by_cases h : n = 0
  · simp [h]
  · simp only [bits, h, ↓reduceIte]
    exact Nat.lt_log2_self.le

structure Sample where
  t : ℝ
  W : ℝ
  g : ℝ
  z : Five
  q : Node

def Valid (p : Params) (a : Sample) :=
  encloses a.q.1 (L p (X a.t a.W a.g)) ∧
  encloses a.q.2 (corrected (L p (X a.t a.W a.g)) (L p a.z))

def majorant (p : Params) (s : ℤ) (a : Sample) :=
  max 0 (F p (s*p.rho) a.t a.W a.g + (1/128:ℝ)^2 / 8 * max 0 (-eval s (L p a.z)))

def samples (d b : ℕ) (f : ℕ → ℕ) (s : ℤ) (a : Sample) :=
  weight f b (value d s a.q)

def mass (p : Params) (j : ℕ) (A : ℝ) (s : ℤ) (xs : List Sample) :=
  adjacent (xs.map fun a => (majorant p s a / A) ^ exponent j) / 256

def total (d b : ℕ) (f : ℕ → ℕ) (xs : List Sample) (s : ℤ) :=
  trap (xs.map (samples d b f s))

theorem zero_branch {p : Params} {xs : List Sample} {m d : ℕ} {s : ℤ}
    (hs : -(m:ℤ) ≤ s ∧ s ≤ m) (hx : ∀ a ∈ xs, Valid p a)
    {N : ℝ} (hn : unitAt d * peak d m (xs.map Sample.q) ≤ N) :
    ∀ a ∈ xs, majorant p s a ≤ N := by
  intro a ha
  obtain ⟨h₁,h₂⟩ := hx a ha
  have hv := peak_bound (d := d) (List.mem_map_of_mem (f := Sample.q) ha) hs
  have hw : (value d s a.q : ℝ) ≤ peak d m (xs.map Sample.q) := Nat.cast_le.mpr hv
  exact (node_envelope p s d a.t a.W a.g a.z a.q h₁ h₂).trans
    ((mul_le_mul_of_nonneg_left hw (unit_pos d).le).trans hn)

theorem one_side {p : Params} {xs : List Sample} {j m : ℕ} (d : ℕ) {s : ℤ}
    (hs : -(m:ℤ) ≤ s ∧ s ≤ m) (hx : ∀ a ∈ xs, Valid p a)
    (hj : 0 < j) {f : ℕ → ℕ} (hf : ∀ i ≤ 8192, meets j i (f i)) :
    let b := bits (peak d m (xs.map Sample.q))
    mass p j (unitAt d * 2^b) s xs ≤ (total d b f xs s : ℝ) / 2^53 := by
  intro b
  have hu := unit_pos d
  have h : ∀ a ∈ xs, (majorant p s a / (unitAt d * 2^b)) ^ exponent j ≤
      (samples d b f s a : ℝ) / 2^45 := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := hx a ha
    have hv : value d s a.q ≤ 2^b :=
      (peak_bound (d := d) (m := m) (List.mem_map_of_mem (f := Sample.q) ha) hs).trans (peak_scale _)
    have he : majorant p s a ≤ unitAt d * value d s a.q :=
      node_envelope p s d _ _ _ _ _ h₁ h₂
    refine le_trans ?_ (weight_bound hj hv hf)
    apply Real.rpow_le_rpow
    · exact div_nonneg (le_max_left ..) (mul_nonneg hu.le (by positivity))
    · rw [← mul_div_mul_left (value d s a.q : ℝ) (2^b) hu.ne']
      exact div_le_div_of_nonneg_right he (by positivity)
    · exact zero_le_one.trans (exponent_ge hj)
  have ht := trap_bound _ _ xs h
  unfold mass total
  refine (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 256)).trans_eq ?_
  ring

/-- Both directions use the same sample list and the same normalization. -/
theorem two_sides {p : Params} {xs : List Sample} {m : ℕ} (d : ℕ) {s : ℤ}
    (hs : -(m:ℤ) ≤ s ∧ s ≤ m) (hx : ∀ a ∈ xs, Valid p a)
    (i : Fin 2426) (hj : 0 < (keyAtIndex i).1)
    {f : ℕ → ℕ} (hf : ∀ k ≤ 8192, meets (keyAtIndex i).1 k (f k)) :
    let b := bits (peak d m (xs.map Sample.q))
    let A := unitAt d * 2^b
    let S := reflected ((shifts m).map (total d b f xs))
    mass p (keyAtIndex i).1 A s xs + mass p (keyAtIndex i).1 A (-s) xs ≤
      (S:ℝ) / 2^53 := by
  intro b A S
  have hn : -(m:ℤ) ≤ -s ∧ -s ≤ m := by omega
  refine (add_le_add (one_side d hs hx hj hf) (one_side d hn hx hj hf)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast reflected_bound hs (total d b f xs)) (by positivity)

#print axioms zero_branch
#print axioms two_sides
end Theory05
