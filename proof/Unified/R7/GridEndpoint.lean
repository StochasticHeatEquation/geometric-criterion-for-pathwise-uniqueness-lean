import Unified.R7.GridExact
import Unified.R7.Shift24
noncomputable section
namespace L29Grid
open Real MeasureTheory Theory05 Theory05.Universal SHEUnified.Group24
set_option maxHeartbeats 1600000

def index (j : ℕ) : ℝ := (j:ℝ)/1000

theorem test_eq (k : Key) (j : ℕ) (θ t : ℝ) :
    test k j θ t = R7Shift.F k.a k.B k.l k.b k.w θ (index j) t := by
  unfold test F R7Shift.F R7Shift.Q
  change (1-(k.l:ℝ)*(t^2-2*(k.b:ℝ)*θ*t+(k.b:ℝ)*θ^2)+(k.a:ℝ)*gauss t+
    (k.B:ℝ)*t^2*gauss t)*(gauss t^(1-2*R7Shift.h (index j))*
    (1+(k.w:ℝ)*gauss t)^(-R7Shift.h (index j))) = _
  rw [show gauss = Unified.Theory07.gauss from rfl]
  ring

theorem lp {k : Key} {j : ℕ} {θ M : ℝ} (hj : 0 < j)
    (h : Lq k j θ M) :
    R7Shift.NormBound (R7Shift.F k.a k.B k.l k.b k.w θ (index j)) (index j) M := by
  have hp : 0 < index j := by unfold index; positivity
  have he : 0 < R7Shift.normExp (index j) := by
    unfold R7Shift.normExp R7Shift.h
    exact div_pos one_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
  rw [R7Shift.NormBound,ite_eq_right hp.ne']
  unfold Lq at h
  simp only [test_eq,max_comm (0:ℝ)] at h
  refine ⟨h.1,?_⟩
  let I := Unified.Theory07.phiZero *
    ∫ t, (max (R7Shift.F k.a k.B k.l k.b k.w θ (index j) t) 0)^(R7Shift.normExp (index j))
  have hi : 0 ≤ I := mul_nonneg Unified.Theory07.phiZero_pos.le
    (integral_nonneg fun t => Real.rpow_nonneg (le_max_right _ _) _)
  have hb : I ^ (R7Shift.normExp (index j))⁻¹ ≤ M := h.2
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hi _) hb he.le
  rw [← Real.rpow_mul hi,inv_mul_cancel₀ he.ne',Real.rpow_one] at hh
  exact hh

theorem endpoint {k : Key} {x : Table.Angle} {ε : ℚ} (h : Pass k x ε) :
    R7Shift.Endpoint k.a k.B k.l k.b k.w (index x.j) (N x) ε := by
  obtain ⟨hn,he,h0,h1,h2⟩ := cert_grid h
  refine ⟨hn,he,?_,?_⟩
  · intro hb
    have hb' : 0 < (k.b:ℝ) := pos_of_mul_pos_left hb (by unfold index; positivity)
    have hj : 0 < x.j := Nat.pos_of_ne_zero (fun hj => by simp [index,hj] at hb)
    exact (h2 ⟨hb',hj⟩).1
  intro θ hθ
  by_cases hj : x.j = 0
  · rw [R7Shift.NormBound,ite_eq_left (by simp [index,hj])]
    exact Filter.Eventually.of_forall fun t => by
      simpa only [test_eq,max_comm (0:ℝ)] using h0 hj θ t
  have hp : 0 < x.j := Nat.pos_of_ne_zero hj
  have hip : 0 < index x.j := by unfold index; positivity
  unfold R7Shift.admissible at hθ
  apply lp hp
  by_cases hb : (k.b:ℝ) = 0
  · rw [ite_eq_left hb] at hθ
    exact hθ.symm ▸ h1 hp hb
  rw [ite_eq_right hb,ite_eq_right hip.ne'] at hθ
  obtain ⟨i,hi,hj',rfl⟩ := hθ
  have hs : (i:ℝ)*R7Shift.step k.a k.B k.l k.b = shift k i := by
    unfold R7Shift.step R7Shift.rad shift
    rw [← mul_div_assoc]
    rfl
  rw [hs]
  exact (h2 ⟨lt_of_le_of_ne h.b (Ne.symm hb),hp⟩).2 i hi hj'

#print axioms endpoint
end L29Grid
