import Unified.Theory05.Integral

noncomputable section
namespace Theory05
open MeasureTheory
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def mesh (x : Sample) : List Sample → Prop
  | [] => True
  | y :: ys => y.t = x.t + 1/128 ∧ mesh y ys

structure Checks (p : Params) (s : ℤ) (f : ℝ → ℝ) (z : ℝ → Five)
    (xs : List Sample) : Prop where
  smooth : Differentiable ℝ f
  twice : Differentiable ℝ (deriv f)
  second : ∀ t, deriv (deriv f) t = eval s (L p (z t))
  contact : ∀ x ∈ xs, Contact p s f z x

theorem cells {p s f z x xs} (h : Checks p s f z (x::xs)) (hm : mesh x xs)
    {j : ℕ} (hj : 0 < j) (d : ℕ) {A : ℝ} (ha : 0 < A) :
    (∫ t in x.t..(xs.getLastD x).t, density f j A t) ≤
      adjacent ((x::xs).map fun a => (cap d s a/A)^exponent j) / 256 := by
  induction xs generalizing x with
  | nil => simp [adjacent,sweep]
  | cons y ys ih =>
    rw [mesh] at hm
    have hc := density_cont h.smooth.continuous hj A
    have h' : Checks p s f z (y::ys) :=
      ⟨h.smooth,h.twice,h.second,fun a ha => h.contact a (List.mem_cons_of_mem _ ha)⟩
    have hcell := integrate_power h.smooth.continuous hj ha hm.1
      (show 0 ≤ cap d s x from mul_nonneg (unit_pos d).le (Nat.cast_nonneg _))
      (show 0 ≤ cap d s y from mul_nonneg (unit_pos d).le (Nat.cast_nonneg _))
      (fun _ hu hu' => continuous_cell h.smooth h.twice h.second d
        (h.contact x (by simp)) (h'.contact y (by simp)) hm.1 hu hu')
    rw [List.getLastD_cons, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable x.t y.t) (hc.intervalIntegrable y.t _)]
    have hsum := add_le_add hcell (ih h' hm.2)
    rw [← add_div] at hsum
    exact hsum

theorem integrated_side {p s f z x xs} (h : Checks p s f z (x::xs)) (hm : mesh x xs)
    {j m : ℕ} (hj : 0 < j) (d : ℕ) (hs : -(m:ℤ) ≤ s ∧ s ≤ m)
    {w : ℕ → ℕ} (hw : ∀ k ≤ 8192, meets j k (w k)) :
    let b := bits (peak d m ((x::xs).map Sample.q))
    let A := unitAt d * 2^b
    (∫ t in x.t..(xs.getLastD x).t, density f j A t) ≤
      (total d b w (x::xs) s : ℝ) / 2^53 := by
  intro b A
  have hu := unit_pos d
  have ha : 0 < A := mul_pos hu (by positivity)
  refine (cells h hm hj d ha).trans ?_
  have hp : ∀ a ∈ x::xs, (cap d s a / A)^exponent j ≤ (samples d b w s a : ℝ)/2^45 := by
    intro a ha'
    have hv : value d s a.q ≤ 2^b :=
      (peak_bound (d := d) (m := m) (List.mem_map_of_mem (f := Sample.q) ha') hs).trans (peak_scale _)
    unfold cap A
    rw [mul_div_mul_left _ _ hu.ne']
    exact weight_bound hj hv hw
  have ht := trap_bound _ _ _ hp
  refine (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 256)).trans_eq ?_
  unfold total
  ring

theorem integrated_pair {p s f g z x xs} (h : Checks p s f z (x::xs))
    (h' : Checks p (-s) g z (x::xs)) (hm : mesh x xs)
    (i : Fin 2426) (hj : 0 < (keyAtIndex i).1) (d m : ℕ)
    (hs : -(m:ℤ) ≤ s ∧ s ≤ m)
    {w : ℕ → ℕ} (hw : ∀ k ≤ 8192, meets (keyAtIndex i).1 k (w k)) :
    let b := bits (peak d m ((x::xs).map Sample.q))
    let A := unitAt d * 2^b
    let S := reflected ((shifts m).map (total d b w (x::xs)))
    (∫ t in x.t..(xs.getLastD x).t, density f (keyAtIndex i).1 A t) +
    (∫ t in x.t..(xs.getLastD x).t, density g (keyAtIndex i).1 A t) ≤ (S:ℝ)/2^53 := by
  intro b A S
  have hn : -(m:ℤ) ≤ -s ∧ -s ≤ m := by omega
  refine (add_le_add (integrated_side h hm hj d hs hw)
    (integrated_side h' hm hj d hn hw)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast reflected_bound hs (total d b w (x::xs))) (by positivity)

theorem continuous_sup {p s f z x xs} (h : Checks p s f z (x::xs)) (hm : mesh x xs)
    (d : ℕ) {N : ℝ} (hn : ∀ a ∈ x::xs, cap d s a ≤ N) :
    ∀ t ∈ Set.Icc x.t (xs.getLastD x).t, max 0 (f t) ≤ N := by
  induction xs generalizing x with
  | nil =>
    intro t ht
    have he : t = x.t := le_antisymm ht.2 ht.1
    rw [he]
    exact (max_le (mul_nonneg (unit_pos d).le (Nat.cast_nonneg _))
      (corrected_cap (h.contact x (by simp)) d (t := x.t) (by norm_num)).1).trans (hn x (by simp))
  | cons y ys ih =>
    intro t ht
    rw [mesh] at hm
    rw [List.getLastD_cons] at ht
    rcases le_total y.t t with hyt|hty
    · exact ih ⟨h.smooth,h.twice,h.second,fun a ha => h.contact a (List.mem_cons_of_mem _ ha)⟩
        hm.2 (fun a ha => hn a (List.mem_cons_of_mem _ ha)) t ⟨hyt,ht.2⟩
    let u := 128*(t-x.t)
    have hu : 0 ≤ u := by unfold u; linarith [ht.1]
    have hv : u ≤ 1 := by unfold u; linarith [hm.1]
    have hc := continuous_cell h.smooth h.twice h.second d (h.contact x (by simp))
      (h.contact y (by simp)) hm.1 hu hv
    rw [show (1-u)*x.t+u*y.t=t by rw [hm.1]; unfold u; ring] at hc
    exact hc.trans ((add_le_add (mul_le_mul_of_nonneg_left (hn x (by simp)) (sub_nonneg.mpr hv))
      (mul_le_mul_of_nonneg_left (hn y (by simp)) hu)).trans_eq (by ring))

#print axioms integrated_pair
#print axioms continuous_sup
end Theory05
