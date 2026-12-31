import Old104OperandStages
noncomputable section
namespace Old104Semantic
open Unified.Theory06
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

def ceilMean (a b : ℤ) := -((-a-b)/2)
def oldSplit : ℕ → List ℤ → List ℤ × List ℤ
  | 0,_ => ([],[])
  | n+1,xs =>
    let t := oldSplit n (List.zipWith ceilMean xs xs.tail)
    (xs[0]?.getD 0 :: t.1,xs[n]?.getD 0 :: t.2)

def values (a : ℕ → ℤ) (n : ℕ) := (List.range n).map a

theorem values_succ (a : ℕ → ℤ) (n : ℕ) :
    values a (n+1) = a 0 :: values (fun i => a (i+1)) n := by
  unfold values
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

theorem values_get (a : ℕ → ℤ) (n i : ℕ) (h : i < n) :
    (values a n)[i]?.getD 0 = a i := by
  have hs : i < (values a n).length := by simpa [values] using h
  rw [List.getElem?_eq_getElem hs,Option.getD_some]
  simp [values]

theorem zip_values (a : ℕ → ℤ) (n : ℕ) :
    List.zipWith ceilMean (values a (n+1)) (values a (n+1)).tail =
      values (fun i => ceilMean (a i) (a (i+1))) n := by
  apply List.ext_getElem
  · simp [values]
  intro i h₁ h₂
  simp [values,List.getElem_zipWith]

theorem tri_step (a : ℕ → ℤ) (k j : ℕ) :
    tri (fun i => ceilMean (a i) (a (i+1))) k j = tri a (k+1) j := by
  induction k generalizing j with
  | zero => simp only [tri,ceilMean]; congr 2; ring
  | succ k ih => simp only [tri,ih]

theorem split_exact (a : ℕ → ℤ) (n : ℕ) :
    oldSplit (n+1) (values a (n+1)) =
      (values (fun k => tri a k 0) (n+1),
       values (fun k => tri a k (n-k)) (n+1)) := by
  induction n generalizing a with
  | zero => simp [oldSplit,values,tri]
  | succ n ih =>
    rw [oldSplit,zip_values,ih]
    dsimp
    rw [values_get a (n+1+1) 0 (by omega),values_get a (n+1+1) (n+1) (by omega)]
    rw [Prod.mk.injEq]
    constructor
    · rw [values_succ (fun k => tri a k 0),tri]
      simp only [List.cons.injEq,true_and]
      unfold values
      apply List.map_congr_left
      intro k hk
      exact tri_step a k 0
    · rw [values_succ (fun k => tri a k (n+1-k)),tri]
      simp only [List.cons.injEq,true_and,Nat.sub_zero]
      unfold values
      apply List.map_congr_left
      intro k hk
      have e : n+1-(k+1)=n-k := by omega
      rw [e]
      exact tri_step a k (n-k)

theorem old_left (a : ℕ → ℤ) (n i : ℕ) (h : i ≤ n) :
    ((oldSplit (n+1) (values a (n+1))).1[i]?).getD 0 = lower a i := by
  rw [split_exact]
  exact values_get _ _ _ (by omega)

theorem old_right (a : ℕ → ℤ) (n i : ℕ) (h : i ≤ n) :
    (((oldSplit (n+1) (values a (n+1))).2.reverse)[i]?).getD 0 = upper n a i := by
  rw [split_exact]
  have hh : i < ((values (fun k => tri a k (n-k)) (n+1)).reverse).length := by
    simp [values]; omega
  rw [List.getElem?_eq_getElem hh,Option.getD_some,List.getElem_reverse]
  simp only [values,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
  unfold upper
  congr 2; omega

#print axioms tri_step
#print axioms split_exact
#print axioms old_left
#print axioms old_right
open CertTree CertStream CertOrdered

/-- The original scalarChild list strip picks the other coordinate exactly;
    the right child is the reversed second edge of old scalarSplit. -/
def legacyChild (nx nb : ℕ) (beta right : Bool) (T : Net) : Net :=
  fun k c i l =>
    let xs := if beta then values (T k c i) nb else values (fun u => T k c u l) nx
    let r := oldSplit (if beta then nb else nx) xs
    let ys := if right then r.2.reverse else r.1
    (ys[if beta then l else i]?).getD 0

theorem legacy_child_eq (nx nb : ℕ) (hn : 0 < nx) (hm : 0 < nb)
    (beta right : Bool) (T : Net) (k c i l : ℕ) (hi : i < nx) (hl : l < nb) :
    legacyChild nx nb beta right T k c i l =
      child (nx-1) (nb-1) T (if beta then .y else .x) right k c i l := by
  have ex : nx-1+1=nx := by omega
  have ey : nb-1+1=nb := by omega
  cases beta <;> cases right
  · simpa only [legacyChild,Bool.false_eq_true,ite_false,child,part,ex] using
      old_left (fun u => T k c u l) (nx-1) i (by omega)
  · simpa only [legacyChild,Bool.false_eq_true,ite_false,ite_true,child,part,ex] using
      old_right (fun u => T k c u l) (nx-1) i (by omega)
  · simpa only [legacyChild,ite_true,Bool.false_eq_true,ite_false,child,part,ey] using
      old_left (T k c i) (nb-1) l (by omega)
  · simpa only [legacyChild,ite_true,child,part,ey] using
      old_right (T k c i) (nb-1) l (by omega)

/-- Connect the exact old split children to the current corner test on the
    same endpoint packets, no recertification of the packed root. -/
theorem child_corners (n m : ℕ) (T : Net) (p : Packet) (beta right : Bool)
    (h : corners n m (legacyChild (n+1) (m+1) beta right T) p) :
    corners n m (child n m T (if beta then .y else .x) right) p := by
  intro k hk c hc i hi j hj
  have e := legacy_child_eq (n+1) (m+1) (by omega) (by omega)
    beta right T k c i j (by omega) (by omega)
  have hp := h k hk c hc i hi j hj
  rw [e] at hp
  simpa only [Nat.add_sub_cancel] using hp

theorem beta_pair_check {α : Type} (n m : ℕ) (T : Net)
    (p q : Packet) (l r : List α)
    (h₀ : corners n m (legacyChild (n+1) (m+1) true false T) p)
    (h₁ : corners n m (legacyChild (n+1) (m+1) true true T) q) :
    check n m T (.split .y (.panel p l) (.panel q r)) := by
  exact ⟨child_corners n m T p true false h₀,child_corners n m T q true true h₁⟩

#print axioms legacy_child_eq
#print axioms child_corners
#print axioms beta_pair_check
/-- Original packed 60-lane ordering: coordinate c, then beta corner,
    then x corner. Here the packet already carries the original signed lanes. -/
def leafLane (p : Packet) (k z : ℕ) : ℤ :=
  tensor p k (z/30) ((z/15)%2) (z%15)

def legacyDominates (nx nb u c : ℕ) (x : ℤ) (v : ℕ → ℤ) : Prop :=
  let i : ℤ := u/nb
  let j : ℤ := u%nb
  let n : ℤ := (nx:ℤ)-1
  let m : ℤ := (nb:ℤ)-1
  n*m*x ≤ (n-i)*((m-j)*v c+j*v (15+c))+
    i*((m-j)*v (30+c)+j*v (45+c))

theorem legacy_corners (n m : ℕ) (T : Net) (p : Packet)
    (h : ∀ k < 22, ∀ u < (n+1)*(m+1), ∀ c < 15,
      legacyDominates (n+1) (m+1) u c
        (T k c (u/(m+1)) (u%(m+1))) (leafLane p k)) :
    corners n m T p := by
  intro k hk c hc i hi j hj
  let u := i*(m+1)+j
  have hi' : i+1 ≤ n+1 := by omega
  have hu₁ : u < (i+1)*(m+1) := by
    unfold u
    rw [Nat.add_mul,one_mul]
    omega
  have hu : u < (n+1)*(m+1) := hu₁.trans_le (Nat.mul_le_mul_right _ hi')
  have ud : u/(m+1)=i := by
    unfold u
    rw [Nat.mul_comm i,Nat.mul_add_div (by omega : 0 < m + 1),Nat.div_eq_of_lt (by omega : j < m + 1),Nat.add_zero]
  have um : u%(m+1)=j := Nat.mul_add_mod_of_lt (by omega : j < m + 1)
  have h₀ := h k (by omega) u hu c hc
  unfold legacyDominates at h₀
  simp only [ud,um,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h₀
  have e0 : leafLane p k c = tensor p k 0 0 c := by
    unfold leafLane
    rw [show c/30=0 by omega,show c/15%2=0 by omega,show c%15=c by omega]
  have e1 : leafLane p k (15+c) = tensor p k 0 1 c := by
    unfold leafLane
    rw [show (15+c)/30=0 by omega,show (15+c)/15%2=1 by omega,show (15+c)%15=c by omega]
  have e2 : leafLane p k (30+c) = tensor p k 1 0 c := by
    unfold leafLane
    rw [show (30+c)/30=1 by omega,show (30+c)/15%2=0 by omega,show (30+c)%15=c by omega]
  have e3 : leafLane p k (45+c) = tensor p k 1 1 c := by
    unfold leafLane
    rw [show (45+c)/30=1 by omega,show (45+c)/15%2=1 by omega,show (45+c)%15=c by omega]
  have ud' : (u:ℤ)/((m:ℤ)+1) = i := by exact_mod_cast ud
  have um' : (u:ℤ)%((m:ℤ)+1) = j := by exact_mod_cast um
  rw [e0,e1,e2,e3,ud',um'] at h₀
  exact h₀

#print axioms legacy_corners
end Old104Semantic