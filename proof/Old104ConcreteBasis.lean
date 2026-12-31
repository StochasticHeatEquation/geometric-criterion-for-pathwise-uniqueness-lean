import Old104ConcreteParameter
noncomputable section
namespace Old104Adapter
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Unified.Local19
open Joint104.Literal.Width
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 512

theorem old_ratio_mem (a k : ℤ) (hk : 0 < k) :
    inside (toI (ratio a k)) ((a:ℝ)/k) := by
  unfold ratio
  rw [divInt_eq,point_eq]
  exact divInt_mem (point_mem a) hk

theorem old_atNode_mem (a b k : ℕ) (hk : 0 < k)
    {u : OldI} {z : ℝ} (hz : inside (toI u) z) :
    inside (toI (atNode a b k u)) ((a:ℝ)/k+((b:ℝ)-a)/k*z) := by
  unfold atNode
  rw [add_eq,mul_eq]
  have h₁ := old_ratio_mem a k (by exact_mod_cast hk)
  have h₂ := old_ratio_mem ((b:ℤ)-a) k (by exact_mod_cast hk)
  push_cast at h₁ h₂
  exact add_mem h₁ (mul_mem h₂ hz)

theorem old_power_len (x : OldI) (n : ℕ) : (powerRow x n).length=n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => simp [powerRow,h1]

theorem headD_atI {row : List OldI} :
    row.headD Joint104.Literal.Fixed.one = Joint104.Literal.Cardinal.atI row 0 ∨ row=[] := by
  cases row <;> simp [Joint104.Literal.Cardinal.atI]

theorem old_power_mem {x : OldI} {v : ℝ} (hx : inside (toI x) v)
    (n i : ℕ) (hi : i<n) :
    inside (toI (Joint104.Literal.Cardinal.atI (powerRow x n) i)) (v^(n-1-i)) := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => omega
  | one =>
    obtain rfl : i=0 := by omega
    simp only [powerRow,Joint104.Literal.Cardinal.atI,List.getElem?_cons_zero,Option.getD_some,one_eq,
      Nat.sub_self,pow_zero]
    exact one_mem
  | more n h0 h1 =>
    rw [powerRow]
    cases i with
    | zero =>
      have hrow : powerRow x (n+1) ≠ [] := by
        intro h
        have := old_power_len x (n+1)
        rw [h,List.length_nil] at this
        omega
      have he := (headD_atI (row:=powerRow x (n+1))).resolve_right hrow
      simp only [Joint104.Literal.Cardinal.atI,List.getElem?_cons_zero,Option.getD_some,
        Nat.sub_zero]
      rw [he,mul_eq]
      have hh := h1 0 (by omega)
      rw [show n+1-1-0=n by omega] at hh
      rw [show n+2-1=n+1 by omega,pow_succ]
      exact mul_mem hh hx
    | succ i =>
      simp only [Joint104.Literal.Cardinal.atI,List.getElem?_cons_succ]
      have hh := h1 i (by omega)
      unfold Joint104.Literal.Cardinal.atI at hh
      rw [show n+2-1-(i+1)=n+1-1-i by omega]
      exact hh

theorem old_choose (i : Fin 20) : choose i.val = Nat.choose 19 i.val := by
  fin_cases i <;> decide +kernel

theorem old_basis_len (x : OldI) : (basis x).length=20 := by
  simp [basis,old_power_len]

theorem old_basis_mem {x : OldI} {v : ℝ} (hx : inside (toI x) v) (i : Fin 20) :
    inside (toI (Joint104.Literal.Cardinal.atI (basis x) i.val))
      ((Nat.choose 19 i.val:ℝ)*v^i.val*(1-v)^(19-i.val)) := by
  have h0 : i.val < (basis x).length := by rw [old_basis_len]; exact i.isLt
  have h1 : 19-i.val < (powerRow x 20).length := by rw [old_power_len]; omega
  have h2 : i.val < (powerRow (delta Joint104.Literal.Fixed.one x) 20).length := by rw [old_power_len]; exact i.isLt
  have ha := old_power_mem hx 20 (19-i.val) (by omega)
  have hd : inside (toI (delta Joint104.Literal.Fixed.one x)) (1-v) := by
    unfold delta
    rw [add_eq,one_eq,neg_eq]
    exact sub_mem one_mem hx
  have hb := old_power_mem hd 20 i.val i.isLt
  unfold Joint104.Literal.Cardinal.atI at ha hb ⊢
  unfold basis at h0 ⊢
  rw [List.getElem?_eq_getElem h0,Option.getD_some,List.getElem_map,List.getElem_zipIdx,List.getElem_zip,List.getElem_reverse]
  simp only [old_power_len,Nat.zero_add]
  rw [List.getElem?_eq_getElem h1,Option.getD_some,show 20-1-(19-i.val)=i.val by omega] at ha
  rw [List.getElem?_eq_getElem h2,Option.getD_some] at hb
  rw [mul_eq,mul_eq,point_eq,old_choose]
  push_cast
  exact mul_mem (mul_mem (point_mem (Nat.choose 19 i.val)) ha) hb

#print axioms old_ratio_mem
#print axioms old_atNode_mem
#print axioms old_power_mem
#print axioms old_choose
#print axioms old_basis_mem
theorem old_span_den (p : ℕ) : 0 < (span p).d := by
  unfold span
  split <;> simp

/-- Exact rational cross-representation identity of old spans and current
    physical panel endpoints (new identity, not any old test rerun). -/
theorem old_span_edges (p : Fin 55) :
    ((span p.val).a:ℝ)/(span p.val).d = edge p.val ∧
    ((span p.val).b:ℝ)/(span p.val).d = edge (p.val+1) := by
  fin_cases p <;> norm_num [span,edge]

theorem old_amplitude_mem (p : Fin 55) (k : Fin 22) :
    inside (toI (Joint104.Literal.Upstream.amplitudeNode p.val
      (Joint104.Literal.Cardinal.node 22 k.val))) (Unified.Local19.amplitudeNode p k) := by
  have h := old_atNode_mem (span p.val).a (span p.val).b (span p.val).d
    (old_span_den p.val) (old_node_mem k)
  unfold Joint104.Literal.Upstream.amplitudeNode Unified.Local19.amplitudeNode
    positivePanel Panel.point node
  dsimp only
  have eq : ((span p.val).a:ℝ)/(span p.val).d +
        (((span p.val).b:ℝ)-(span p.val).a)/(span p.val).d*
          ((1-Real.cos (angle 22 k))/2) =
      edge p.val+(edge (p.val+1)-edge p.val)*(1-Real.cos (angle 22 k))/2 := by
    rw [sub_div,(old_span_edges p).1,(old_span_edges p).2]
    ring
  rw [eq] at h
  exact h

def oldBasisMatrix (p : Fin 55) :=
  Joint104.Control.basisPanel p.val (Joint104.Literal.Cardinal.nodes 22)

theorem old_basisPanel_at (p : Fin 55) (k : Fin 22) :
    ((oldBasisMatrix p)[k.val]?.getD []) =
      basis (Joint104.Literal.Upstream.amplitudeNode p.val (Joint104.Literal.Cardinal.node 22 k.val)) := by
  unfold oldBasisMatrix Joint104.Control.basisPanel Joint104.Literal.Cardinal.nodes
  have h : k.val < (List.range 22).length := by simp
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.map_some,
    Option.getD_some,List.getElem_range]

theorem old_basisPanel_mem (p : Fin 55) (k : Fin 22) (i : Fin 20) :
    inside (toI (Joint104.Literal.Cardinal.atI ((oldBasisMatrix p)[k.val]?.getD []) i.val))
      (CertBatch.b19 (p,k) i) := by
  rw [old_basisPanel_at]
  exact old_basis_mem (old_amplitude_mem p k) i

#print axioms old_span_edges
#print axioms old_amplitude_mem
#print axioms old_basisPanel_mem
theorem old_basis_matrix_len (p : Fin 55) : (oldBasisMatrix p).length=22 := by
  simp [oldBasisMatrix,Joint104.Control.basisPanel,Joint104.Literal.Cardinal.nodes]

theorem old_basis_matrix_row_len (p : Fin 55) (k : Fin 22) :
    ((oldBasisMatrix p)[k.val]?.getD []).length=20 := by
  rw [old_basisPanel_at,old_basis_len]

end Old104Adapter
