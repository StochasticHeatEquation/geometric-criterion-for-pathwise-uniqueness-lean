import Unified.Theory03.HeatRows

namespace Unified.Theory03.Fixed
set_option maxRecDepth 16384
set_option maxHeartbeats 90000000

def logIndex (k : ℕ) : Option ℕ :=
  if k < 94 then some ((k-34)/5)
  else if k < 142 then none
  else some (k-550+12)

def exactCell (p : Payload) (j : ℕ) : Bool :=
  decide ((slotValue p.choice j).hi * 2^p.exponent < (p.word j + 1) * S)

theorem all_cells :
    payloads.all (fun p => (List.range 19).all (exactCell p)) = true := by
  decide +kernel

theorem actual_reads :
    (List.range 26).all (fun i => heatRows.any (fun r =>
      (payloads[r.ref]?.map fun p => logIndex p.choice) == some (some i))) = true := by
  decide +kernel

theorem get_payload {r : HeatRow} (h : r ∈ heatRows) :
    r.position < 12548 ∧ ∃ p, payloads[r.ref]? = some p ∧ p ∈ payloads := by
  have hg := List.all_eq_true.mp archive_checked.2.1 r h
  simp only [validRef,decide_eq_true_eq] at hg
  exact ⟨hg.1,_,List.getElem?_eq_getElem hg.2,List.getElem_mem _⟩

theorem read_witness (i : ℕ) (hi : i < 26) :
    ∃ (r : HeatRow) (p : Payload), r ∈ heatRows ∧ payloads[r.ref]? = some p ∧
      logIndex p.choice = some i := by
  have h := List.all_eq_true.mp actual_reads i (List.mem_range.mpr hi)
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp h
  obtain ⟨_,p,hp,_⟩ := get_payload hr
  refine ⟨r,p,hr,hp,?_⟩
  simpa only [hp,Option.map_some,beq_iff_eq,Option.some.injEq] using he

noncomputable section

theorem exact_round {p : Payload} (hp : p ∈ payloads) (j : ℕ) (hj : j < 19) :
    p.raw j = lower p.choice j ∧
    (p.word j : ℝ) ≤ coefficient p.choice j * 2^p.exponent ∧
    coefficient p.choice j * 2^p.exponent < (p.word j:ℝ)+1 := by
  have h := List.all_eq_true.mp table_checked p hp
  obtain ⟨hk,e,l,_⟩ := checked_error p h j hj
  have hu := List.all_eq_true.mp (List.all_eq_true.mp all_cells p hp) j (List.mem_range.mpr hj)
  have hle : Holds (slotValue p.choice j) (coefficient p.choice j) :=
    values_link p.choice hk j
  have hpow : (0:ℝ) < 2^p.exponent := by positivity
  refine ⟨e,(div_le_iff₀ hpow).mp (sub_nonneg.mp l),?_⟩
  simp only [exactCell,decide_eq_true_eq] at hu
  have hcast : ((slotValue p.choice j).hi:ℝ)*2^p.exponent < ((p.word j:ℝ)+1)*S :=
    by exact_mod_cast hu
  apply lt_of_mul_lt_mul_right _ scale_pos.le
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hle.2 hpow.le).trans_lt hcast

theorem archive_floor (r : HeatRow) (hr : r ∈ heatRows) :
    ∃ p, payloads[r.ref]? = some p ∧ selected p.choice ∧
    ∀ j < 19, readSigned 320 p.lowers j = lower p.choice j ∧
      readSigned 96 p.coefficients j = ⌊coefficient p.choice j * 2^p.exponent⌋ ∧
      0 ≤ coefficient p.choice j - p.decoded j ∧
      coefficient p.choice j - p.decoded j < 1/2^p.exponent := by
  obtain ⟨_,p,he,hp⟩ := get_payload hr
  have hc := List.all_eq_true.mp table_checked p hp
  refine ⟨p,he,(checked_error p hc 0 (by decide)).1,?_⟩
  intro j hj
  obtain ⟨a,b,c⟩ := exact_round hp j hj
  have hpow : (0:ℝ) < 2^p.exponent := by positivity
  refine ⟨a,(Int.floor_eq_iff.mpr ⟨b,c⟩).symm, (checked_error p hc j hj).2.2.1,?_⟩
  unfold Payload.decoded
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpow, add_comm (1:ℝ)]
  exact c

#print axioms all_cells
#print axioms actual_reads
#print axioms get_payload
#print axioms read_witness
#print axioms exact_round
#print axioms archive_floor
end
end Unified.Theory03.Fixed
