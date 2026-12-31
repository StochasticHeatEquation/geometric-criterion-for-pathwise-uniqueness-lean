import Unified.Joint104.ShiftTerms

-- Upstream/Positive
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

def U : Nat := 2^224
def ceilings (a b : Nat) := Nat.div (Nat.add a (Nat.sub b 1)) b

theorem cast_ceilings (a b : Nat) (hb : 0 < b) :
    (ceilings a b : Int) = up a b := by
  change (↑((a+(b-1))/b) : Int) = -(- (a:Int)/(b:Int))
  rw [Int.natCast_ediv,Int.natCast_add,Int.natCast_sub hb, Int.natCast_one]
  have h : 0 < (b:Int) := by omega
  apply (Int.ediv_eq_iff_of_pos h).mpr
  have p := (Int.ediv_eq_iff_of_pos (x:=-(a:Int)) h).mp rfl
  rw [Int.neg_mul]
  omega

abbrev NI := Nat × Nat
def toI (a : NI) : I := ⟨a.1,a.2⟩
def fromI (x : I) : NI := (x.lo.toNat,x.hi.toNat)

theorem to_fromI {x : I} (a : 0 ≤ x.lo) (b : x.lo ≤ x.hi) : toI (fromI x) = x := by
  simp [toI,fromI,Int.toNat_of_nonneg a,Int.toNat_of_nonneg (Int.le_trans a b)]

def pMul (x y : NI) : NI :=
  let lo := x.1*y.1
  let hi := x.2*y.2
  if Nat.ble x.1 x.2 && Nat.ble y.1 y.2 then
    (lo >>> 224, (hi+(U-1)) >>> 224)
  else fromI (mul (toI x) (toI y))

theorem castmin (a b : Nat) : (↑(min a b) : Int) = min (a:Int) b := by omega
theorem castmax (a b : Nat) : (↑(max a b) : Int) = max (a:Int) b := by omega

theorem to_mul (x y : NI) : toI (pMul x y) = mul (toI x) (toI y) := by
  unfold pMul
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    have a := Nat.mul_le_mul_left x.1 h.2
    have b := Nat.mul_le_mul_left x.2 h.2
    have c := Nat.mul_le_mul_right y.1 h.1
    have d := Nat.mul_le_mul_right y.2 h.1
    have eq (z : Nat) : (↑((z+(U-1)) >>> 224) : Int) = up z S := by
      rw [Nat.shiftRight_eq_div_pow]
      exact cast_ceilings z U (by decide)
    simp only [toI,mul,← Int.natCast_mul,← castmin,← castmax,
      Nat.min_eq_left a,Nat.min_eq_left b,Nat.min_eq_left c,
      Nat.max_eq_right a,Nat.max_eq_right b,Nat.max_eq_right d,eq]
    rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv]
    rfl
  · have nz : 0 ≤ (mul (toI x) (toI y)).lo ∧ 0 ≤ (mul (toI x) (toI y)).hi := by
      unfold mul toI up S
      simp only [←Int.natCast_mul,←castmax,←castmin]
      omega
    unfold toI fromI at *
    rw [Int.toNat_of_nonneg nz.1,Int.toNat_of_nonneg nz.2]

def pOne : NI := (U,U)
def pInv (x : NI) : NI := (U*U/x.2,ceilings (U*U) x.1)

theorem to_inv (x : NI) : toI (pInv x) = inv (toI x) := by
  have e : (ceilings (U*U) x.1 : Int) = up (U*U:Nat) x.1 := by
    by_cases p : x.1 = 0
    · rw [p];rfl
    · exact cast_ceilings _ _ (by omega)
  simp only [toI,pInv,inv,Int.natCast_ediv,e,Int.natCast_mul]
  rfl

def pAdd (x y : NI) : NI := (x.1+y.1,x.2+y.2)
theorem to_add (x y : NI) : toI (pAdd x y) = add (toI x) (toI y) := by
  simp only [pAdd,add,toI,Int.natCast_add]

def pComp (x : NI) : NI := (U-x.2,U-x.1)
theorem to_comp {x : NI} (h : x.2 ≤ U) (a : x.1 ≤ x.2) :
    toI (pComp x) = Width.delta one (toI x) := by
  have e : (U:Int) = S := rfl
  simp only [pComp,Width.delta,one,Fixed.point,toI,add,neg,Int.natCast_sub h,
    Int.natCast_sub (Nat.le_trans a h),e,Int.one_mul,Int.sub_eq_add_neg]

#print axioms to_mul
end Joint104.Literal.Upstream

-- Upstream/ShiftNat
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

def pPowers (x q : NI) : Nat → List NI
  | 0 => [q]
  | n+1 =>
    let v := pPowers x q n
    pMul (v.headD q) x :: v

theorem pHead (xs : List NI) (q : NI) :
    toI (xs.headD q) = (xs.map toI).headD (toI q) := by cases xs <;> rfl

theorem pProds (x q : NI) (n : Nat) :
    (pPowers x q n).map toI = productsFrom (toI x) (toI q) (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pPowers,productsFrom,List.map_cons,to_mul,pHead,ih]

theorem pPower (x : NI) (n : Nat) :
    (pPowers x pOne n).map toI = Width.powerRow (toI x) (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pPowers,Width.powerRow,List.map_cons,to_mul,pHead,ih]
    rfl

def pScale (a : NI) (k : Nat) := (a.1*k,a.2*k)

theorem pScale_ok (a : NI) (k : Nat) :
    toI (pScale a k) = mul (toI a) (Fixed.point k) ∨ a.2 < a.1 := by
  by_cases h : a.1 ≤ a.2
  · left
    have e : Fixed.point k = toI (k*U,k*U) := by
      simp only [Fixed.point,toI,Int.natCast_mul];rfl
    rw [e,←to_mul]
    unfold pMul
    simp only [Nat.ble_eq.mpr h,Nat.ble_eq.mpr (Nat.le_refl (k*U)),Bool.and_self,if_true]
    have s (z : Nat) : (z*(k*U)) >>> 224 = z*k := by
      rw [Nat.shiftRight_eq_div_pow,←Nat.mul_assoc]
      exact Nat.mul_div_cancel _ (by decide : U > 0)
    have t (z : Nat) : (z*(k*U)+(U-1)) >>> 224 = z*k := by
      rw [Nat.shiftRight_eq_div_pow,←Nat.mul_assoc]
      unfold U
      omega
    rw [s,t]
    rfl
  · right;omega

def scaleOrMul (a : NI) (k : Nat) :=
  if Nat.ble a.1 a.2 then pScale a k else pMul a (k*U,k*U)

theorem scaleOrMul_ok (a : NI) (k : Nat) :
    toI (scaleOrMul a k) = mul (toI a) (Fixed.point k) := by
  unfold scaleOrMul
  split
  · rename_i b
    exact (pScale_ok a k).resolve_right (Nat.not_lt.mpr (Nat.ble_eq.mp b))
  · rw [to_mul];simp only [toI,Fixed.point,Int.natCast_mul];rfl

def pAssemble : List NI → List NI → Nat → List NI
  | x::xs,y::ys,i => scaleOrMul (pMul x y) (Width.choose i) :: pAssemble xs ys (i+1)
  | _,_,_ => []

theorem pAssembled (xs ys : List NI) (i : Nat) :
    (pAssemble xs ys i).map toI = (((xs.map toI).zip (ys.map toI)).zipIdx i).map
      (fun t => mul (mul t.1.1 t.1.2) (Fixed.point (Width.choose t.2))) := by
  induction xs generalizing ys i with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [pAssemble,List.map_cons,List.zip_cons_cons,List.zipIdx_cons,
        scaleOrMul_ok,to_mul,ih]

def pShift (v h : NI) :=
  let u := pComp v
  let z := pMul v h
  let d := pAdd u z
  let invD := pMul pOne (pInv d)
  let a := pMul u invD
  let b := pMul z invD
  let q := (pPowers invD pOne 6).headD pOne
  (d,pAssemble (pPowers a q 19) (pPowers b pOne 19).reverse 0)

theorem pShift_ok {v : NI} (h : NI) (b : v.2 ≤ U) (c : v.1 ≤ v.2) :
    shiftTerms (toI v) (toI h) = (toI (pShift v h).1, (pShift v h).2.map toI) := by
  unfold shiftTerms pShift
  simp only [pAssembled,List.map_reverse,pHead,pPower,pProds,to_add,to_inv,to_mul,to_comp b c]
  rfl
#print axioms pShift_ok
end Joint104.Literal.Upstream
