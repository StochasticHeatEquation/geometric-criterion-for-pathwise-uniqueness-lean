import Unified.Theory03.Interval

namespace Unified.Theory03.Fixed
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem odd_correct {u : I} {w : ℝ} (h : Holds u w) (n : ℕ) (hn : n ≤ 75) :
    Holds (oddTerms u n) (horner id w n (75-n)) := by
  induction n with
  | zero => simpa [oddTerms,horner] using of_point 0
  | succ n ih =>
    have h1 : Holds one 1 := by simpa [one] using of_point 1
    have hk : (0:ℝ) < ((2*(74-(n:ℤ))+1 : ℤ):ℝ) := by
      exact_mod_cast (show (0:ℤ) < 2*(74-(n:ℤ))+1 by omega)
    have hh := of_divInt h1 hk
    have heq : ((2*(74-(n:ℤ))+1 : ℤ):ℝ) = 2*((75-(n+1):ℕ):ℝ)+1 := by
      rw [show (74:ℤ)-n = ((75-(n+1):ℕ):ℤ) by omega]
      push_cast
      rfl
    rw [heq] at hh
    rw [horner, id_eq, show 75-(n+1)+1 = 75-n by omega, mul_comm w]
    exact of_add (of_mul (ih (by omega)) h) hh

theorem unit_correct {a : I} {m : ℝ} (h : Holds a m) (ha : 0 ≤ a.lo)
    (hm : 1 ≤ m) (hm' : m ≤ 2) : Holds (logUnit a) (Real.log m) := by
  have h1 : Holds one 1 := by simpa [one] using of_point 1
  have h2 : Holds two 2 := by simpa [two] using of_point 2
  have hp : (0:ℝ) < ((add a one).lo:ℝ) := by
    simp only [add, one, point, Int.cast_add, one_mul]
    exact add_pos_of_nonneg_of_pos (by exact_mod_cast ha) scale_pos
  let z := divide (add a (neg one)) (add a one)
  have hz : Holds z (ratio m) := by
    rw [ratio, div_eq_mul_inv, sub_eq_add_neg]
    exact of_mul (of_add h (of_neg h1)) (of_inv (of_add h h1) hp)
  have hw : Holds (mul z z) (ratio m ^ 2) := by rw [sq]; exact of_mul hz hz
  have ht := of_mul (of_mul h2 hz) (odd_correct hw 75 le_rfl)
  let y := 2*ratio m*horner id (ratio m ^ 2) 75 0
  have he : Holds ⟨0,1⟩ (Real.log m - y) := by
    obtain ⟨l,r⟩ := tail hm hm'
    have es : eps * S = 1 := by norm_num [eps,S]
    simp only [Holds,Int.cast_zero,Int.cast_one]
    exact ⟨mul_nonneg l scale_pos.le, (mul_le_mul_of_nonneg_right r scale_pos.le).trans es.le⟩
  have hsum : Holds (logUnit a) (y + (Real.log m-y)) := of_add ht he
  rwa [show y + (Real.log m-y) = Real.log m by ring] at hsum

theorem logAt_correct {n : ℤ} (hn : inRange n = true) :
    Holds (logAt n) (Real.log ((n:ℝ)/S)) := by
  simp only [inRange,decide_eq_true_eq] at hn
  obtain ⟨hn,hk,h₁,h₂⟩ := hn
  let k := exponent n
  let v := n*2^(-k).toNat
  let m := (v:ℝ)/S
  have hs := scale_pos
  have hl : 1 ≤ m := (le_div_iff₀ hs).mpr (by rw [one_mul]; exact_mod_cast h₁)
  have hu : m ≤ 2 := (div_le_iff₀ hs).mpr (by exact_mod_cast h₂)
  have ee : mantissa n = ⟨v,v⟩ := ite_eq_right (not_le.mpr hk)
  have hx : Holds (mantissa n) m := by
    rw [ee]
    simp [Holds,m,div_mul_cancel₀ _ hs.ne']
  have ha : 0 ≤ (mantissa n).lo := by
    rw [ee]
    exact le_trans (by decide : (0:ℤ) ≤ S) h₁
  have ht : Holds lnTwo (Real.log 2) :=
    unit_correct (a := two) (by simpa [two] using of_point 2) (by decide) (by norm_num) le_rfl
  have eq : (n:ℝ)/S = m * (2:ℝ)^k := by
    have he : ((-k).toNat:ℤ) = -k := Int.toNat_of_nonneg (by unfold k; omega)
    unfold m v
    push_cast
    rw [← zpow_natCast (2:ℝ) (-k).toNat, he, zpow_neg]
    have hp : (2:ℝ)^k ≠ 0 := by positivity
    field_simp
  rw [eq, Real.log_mul (by linarith) (by positivity), Real.log_zpow]
  exact of_add (unit_correct hx ha hl hu) (of_mul (of_point k) ht)

theorem cache_correct (i : ℕ) (hi : i < 26) (x : ℝ)
    (hx : Holds (arg i) x) :
    ∃ b, cacheLogs[i]? = some b ∧ Holds b (Real.log x) := by
  have h := List.all_eq_true.mp ranges
  have hm : i ∈ List.range 26 := List.mem_range.mpr hi
  have hl := h (arg i).lo (List.mem_flatMap.mpr ⟨i,hm,by simp⟩)
  have hu := h (arg i).hi (List.mem_flatMap.mpr ⟨i,hm,by simp⟩)
  refine ⟨logGrid (arg i), ?_, ?_⟩
  · rw [exactLogs,List.getElem?_map,List.getElem?_eq_getElem (by simpa)]
    simp
  have hp : 0 < (arg i).lo := by simp only [inRange,decide_eq_true_eq] at hl; exact hl.1
  have l := (div_le_iff₀ scale_pos).mpr hx.1
  have u := (le_div_iff₀ scale_pos).mpr hx.2
  have pos : 0 < ((arg i).lo:ℝ)/S := div_pos (by exact_mod_cast hp) scale_pos
  exact ⟨(logAt_correct hl).1.trans (mul_le_mul_of_nonneg_right
    (Real.log_le_log pos l) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.log_le_log (pos.trans_le l) u) scale_pos.le).trans (logAt_correct hu).2⟩

/-- Exact grid before interval evaluation. The first twelve points are
25/1000 + i (99/100 - 25/1000) / 11. -/
def rationalArg (i : ℕ) : ℤ × ℤ :=
  if i < 12 then (275 + 965*(i:ℤ), 11000)
  else if i < 19 then (([2,9,20,42,60,78,90][i-12]?).getD 0, 100)
  else (([10,20,42,63,78,88,95][i-19]?).getD 0, 100)

def gridTest (i : ℕ) : Bool :=
  let (p,q) := rationalArg i
  decide (0 < p ∧ p < q ∧ (arg i).lo*q ≤ p*S ∧ p*S ≤ (arg i).hi*q)

theorem gridChecked : (List.range 26).all gridTest = true := by decide +kernel

theorem original_log_values (i : ℕ) (hi : i < 26) :
    let x := ((rationalArg i).1 : ℝ) / (rationalArg i).2
    0 < x ∧ x < 1 ∧ ∃ b, cacheLogs[i]? = some b ∧ Holds b (Real.log x) := by
  have h := List.all_eq_true.mp gridChecked i (List.mem_range.mpr hi)
  unfold gridTest at h
  dsimp only
  generalize rationalArg i = v at h ⊢
  obtain ⟨p,q⟩ := v
  simp only [decide_eq_true_eq] at h
  obtain ⟨hp,hpq,hl,hu⟩ := h
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have pq : (p:ℝ) < q := by exact_mod_cast hpq
  have hq := pp.trans pq
  refine ⟨div_pos pp hq, (div_lt_one hq).mpr pq, cache_correct i hi _ ?_⟩
  unfold Holds
  dsimp only
  rw [div_mul_eq_mul_div, le_div_iff₀ hq, div_le_iff₀ hq]
  exact_mod_cast And.intro hl hu

#print axioms gridChecked
#print axioms original_log_values
#print axioms odd_correct
#print axioms unit_correct
#print axioms logAt_correct
#print axioms cache_correct
end
end Unified.Theory03.Fixed
