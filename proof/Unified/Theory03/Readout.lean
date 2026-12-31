import Unified.Theory03.Archive

namespace Unified.Theory03.Fixed
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Column where the chosen argument's logarithm is used directly. -/
def logColumn (k : ℕ) : ℕ :=
  if k < 94 then
    match (k-34)%5 with
    | 0 => 6
    | 1 => 9
    | _ => 0
  else if k < 557 then 16 else 9

def logOperand (k : ℕ) (x l : ℝ) : ℝ :=
  if k < 94 then
    match (k-34)%5 with
    | 0 => 1+l
    | 1 => 2*(1+l)
    | _ => 2*(1-l)
  else if k < 557 then -((1-x+x*l)/(x*(1-x)^2))
  else -(1-x*(1-l))

def logOperandI (k : ℕ) (x l : I) : I :=
  if k < 94 then
    match (k-34)%5 with
    | 0 => add one l
    | 1 => mul two (add one l)
    | _ => mul two (add one (neg l))
  else if k < 557 then
    let d := add one (neg x)
    neg (divide (add d (mul x l)) (mul x (square d)))
  else neg (add one (neg (mul x (add one (neg l)))))

/-- This is an identity for arbitrary tables, before any numerical comparison. -/
theorem column_read (k i : ℕ) (h : logIndex k = some i) (ls es ns : List I) :
    logColumn k < 19 ∧
    (values ls es ns k).lookup (logColumn k) =
      some (logOperandI k (arg i) (ls[i]?.getD one)) ∧
    coefficient k (logColumn k) = logOperand k (gridX i) (Real.log (gridX i)) := by
  unfold logIndex at h
  by_cases a : k < 94
  · rw [ite_eq_left a,Option.some.injEq] at h
    subst i
    simp only [logColumn, logOperandI, logOperand, coefficient, values, realValues, ite_eq_left a]
    cases (k-34)%5 with
    | zero => exact ⟨by decide,rfl,rfl⟩
    | succ n =>
      cases n with
      | zero => exact ⟨by decide,rfl,rfl⟩
      | succ n => exact ⟨by change 0 < (19:ℕ); decide,rfl,rfl⟩
  rw [ite_eq_right a] at h
  by_cases b : k < 142
  · simp [b] at h
  rw [ite_eq_right b,Option.some.injEq] at h
  subst i
  by_cases c : k < 557
  · simp only [logColumn, logOperandI, logOperand, coefficient, values, realValues,
      ite_eq_right a,ite_eq_right b,ite_eq_left c]
    exact ⟨by decide,rfl,rfl⟩
  · simp only [logColumn, logOperandI, logOperand, coefficient, values, realValues,
      ite_eq_right a,ite_eq_right b,ite_eq_right c]
    exact ⟨by decide,rfl,rfl⟩

theorem actual_log_operand (i : ℕ) (hi : i < 26) :
    ∃ (r : HeatRow) (p : Payload) (l : I),
      r ∈ heatRows ∧ payloads[r.ref]? = some p ∧ logIndex p.choice = some i ∧
      cacheLogs[i]? = some l ∧ Holds l (Real.log (gridX i)) ∧
      let j := logColumn p.choice
      let y := logOperand p.choice (gridX i) (Real.log (gridX i))
      j < 19 ∧ slotValue p.choice j = logOperandI p.choice (arg i) l ∧
      Holds (slotValue p.choice j) y ∧
      p.word j = ⌊y*2^p.exponent⌋ ∧ 0 ≤ y - p.decoded j ∧ y - p.decoded j < 1/2^p.exponent := by
  obtain ⟨r,p,hr,hp,hi'⟩ := read_witness i hi
  obtain ⟨_,_,l,hl,hy⟩ := original_log_values i hi
  obtain ⟨hj,he,hc⟩ := column_read p.choice i hi' cacheLogs cacheExps cacheNegExps
  obtain ⟨p',he',hs,ht⟩ := archive_floor r hr
  rw [hp, Option.some.injEq] at he'
  subst p'
  refine ⟨r,p,l,hr,hp,hi',hl,hy,hj,?_,?_⟩
  · unfold slotValue
    rw [he,hl]
    rfl
  · rw [← hc]
    exact ⟨values_link p.choice hs _, (ht _ hj).2⟩

def powerBox (i : ℕ) (q : I) := expGrid (mul (cacheLogs[i]?.getD one) q)

/-- The grid bases lie strictly between zero and one. The upper exponent
gives the lower power, also when both exponents are negative. -/
theorem power_endpoints (i : ℕ) (hi : i < 26) {q : I} {t : ℝ} (ht : Holds q t) :
    let x := gridX i
    let b := powerBox i q
    (b.lo:ℝ)/S ≤ x ^ ((q.hi:ℝ)/S) ∧
    x ^ ((q.hi:ℝ)/S) ≤ x^t ∧ x^t ≤ x ^ ((q.lo:ℝ)/S) ∧
    x ^ ((q.lo:ℝ)/S) ≤ (b.hi:ℝ)/S := by
  obtain ⟨hx,hu,_⟩ := original_log_values i hi
  have l := (div_le_iff₀ scale_pos).mpr ht.1
  have u := (le_div_iff₀ scale_pos).mpr ht.2
  have hl : Holds q ((q.lo:ℝ)/S) := by
    unfold Holds
    rw [div_mul_cancel₀ _ scale_pos.ne']
    exact ⟨le_rfl,ht.1.trans ht.2⟩
  have hr : Holds q ((q.hi:ℝ)/S) := by
    unfold Holds
    rw [div_mul_cancel₀ _ scale_pos.ne']
    exact ⟨ht.1.trans ht.2,le_rfl⟩
  exact ⟨(div_le_iff₀ scale_pos).mpr (cached_rpow i hi hr).1,
    Real.rpow_le_rpow_of_exponent_ge hx hu.le u,
    Real.rpow_le_rpow_of_exponent_ge hx hu.le l,
    (le_div_iff₀ scale_pos).mpr (cached_rpow i hi hl).2⟩

#print axioms column_read
#print axioms actual_log_operand
#print axioms power_endpoints
end
end Unified.Theory03.Fixed
