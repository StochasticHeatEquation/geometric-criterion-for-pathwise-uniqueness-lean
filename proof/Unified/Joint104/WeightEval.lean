import Unified.Joint104.WeightRows

-- Upstream/Quick
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024

def bitCandidate (n : Nat) :=
  [128,64,32,16,8,4,2,1].foldl (fun a k =>
    if Nat.ble (Nat.pow 2 (Nat.add a k)) n then Nat.add a k else a) 0
def bits (n : Nat) :=
  let k := bitCandidate n
  if Nat.ble (2^k) n && Nat.ble (n+1) (2^(k+1)) then k else n.log2

theorem bits_eq (n : Nat) : bits n = n.log2 := by
  unfold bits;dsimp only
  split
  · rename_i e
    simp only [Bool.and_eq_true,Nat.ble_eq] at e
    have h : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) e.1)
    exact Nat.le_antisymm ((Nat.le_log2 h).2 e.1)
      (Nat.le_of_lt_succ ((Nat.log2_lt h).2 e.2))
  · rfl

def lowExp (y : Nat) : Nat → Nat
  | 0 => U
  | i+1 => Nat.add U (Nat.div (Nat.shiftRight (Nat.mul (lowExp y i) y) 224) (Nat.sub 42 i))
def highExp (y : Nat) : Nat → Nat
  | 0 => U
  | i+1 => Nat.add U (ceilings (Nat.mul (highExp y i) (Nat.add y 1)) (Nat.mul U (Nat.sub 42 i)))

theorem smallTerms (y i : Nat) (hi : i ≤ 42) :
    fastTerms y i = ⟨lowExp y i,highExp y i⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have pos : 0 < U*(42-i) := Nat.mul_pos (by decide) (by omega)
    rw [fastTerms,ih (by omega),lowExp,highExp]
    change (⟨S + ((lowExp y i:Int)*y / S) / (42-(i:Int)),
      S + up ((highExp y i:Int)*(y+1)) (S*(42-(i:Int)))⟩ : I) =
      ⟨↑(U+((lowExp y i*y) >>> 224)/(42-i)),↑(U+ceilings (highExp y i*(y+1)) (U*(42-i)))⟩
    rw [Nat.shiftRight_eq_div_pow,Int.natCast_add,Int.natCast_add,cast_ceilings _ _ pos,
      Int.natCast_ediv,Int.natCast_ediv,Int.natCast_mul,Int.natCast_mul,
      Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.natCast_sub (by omega)]
    rfl

def oddLog (u : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Nat.add (Nat.shiftRight (Nat.mul u (oddLog u i)) 224)
    (Nat.div U (Nat.sub 149 (Nat.mul 2 i)))

theorem oddLog_eq (u i : Nat) (hi : i ≤ 75) :
    logSeries u i = (oddLog u i : Int) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [logSeries,ih (by omega),oddLog]
    change (u:Int)*(oddLog u i:Int)/S + S/(149-2*(i:Int)) =
      (↑(((u*oddLog u i) >>> 224) + U / (149-2*i)):Int)
    rw [Nat.shiftRight_eq_div_pow,Int.natCast_add,Int.natCast_ediv,Int.natCast_ediv,
        Int.natCast_mul,Int.natCast_sub (by omega),Int.natCast_mul]
    rfl
#print axioms smallTerms
end Joint104.Literal.Upstream

-- Upstream/Horner
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

def quickExpTerms (y : Int) : I :=
  if y < 0 then fastTerms y 42 else ⟨lowExp y.toNat 42,highExp y.toNat 42⟩

theorem terms_eq (y : Int) : quickExpTerms y = fastTerms y 42 := by
  unfold quickExpTerms
  split
  · rfl
  · have a := smallTerms y.toNat 42 (by decide)
    rw [Int.toNat_of_nonneg (by omega)] at a
    exact a.symm

def quickLogTerms (u : Int) : Int :=
  if u < 0 then logSeries u 75 else oddLog u.toNat 75

theorem logs_eq (u : Int) : quickLogTerms u = logSeries u 75 := by
  unfold quickLogTerms
  split
  · rfl
  · have a := oddLog_eq u.toNat 75 (by decide)
    rw [Int.toNat_of_nonneg (by omega)] at a
    exact a.symm

def count (n : Int) := bits n.toNat - 221
def expPos (n : Int) :=
  let k := count n
  let y := n / 2^k
  Trans.squares (add (quickExpTerms y) ⟨0,1⟩) k

def quickExp (n : Int) := if n < 0 then divide one (expPos (-n)) else expPos n

theorem count_eq (n : Int) : count n = Trans.halvings n := by rw [count,bits_eq];rfl

theorem exp_eq (n : Int) : quickExp n = fastExp n := by
  simp only [quickExp,fastExp,positiveExp,expPos,count_eq,terms_eq]

def quickLog (ln : I) (n : Int) :=
  let k := (bits n.toNat : Int)-224
  let a := if 0 ≤ k then n/2^k.toNat else n*2^(-k).toNat
  let z := ((a-S)*S)/(a+S)
  let t := quickLogTerms (z*z/S)
  let v := 2*(z*t/S)
  add ⟨v,v+64⟩ (mul (Fixed.point k) ln)

theorem log_eq (ln n) : quickLog ln n = fastLog ln n := by
  have h : (Trans.mantissa n).lo =
      (if 0 ≤ Trans.exponent n then n / 2^(Trans.exponent n).toNat
       else n * 2^(-(Trans.exponent n)).toNat) := by
    unfold Trans.mantissa
    dsimp only
    split <;> rfl
  have q : quickLogTerms = fun z => logSeries z 75 := funext logs_eq
  unfold quickLog fastLog
  rw [h,bits_eq,q] <;> rfl

def expEff (x : I) : I := ⟨(quickExp x.lo).lo,(quickExp x.hi).hi⟩
def logEff (ln x : I) : I := ⟨(quickLog ln x.lo).lo,(quickLog ln x.hi).hi⟩
def legalEff (x : I) :=
  x.lo ≤ x.hi ∧ count x.lo.natAbs ≤ 20 ∧ count x.hi.natAbs ≤ 20
instance (x) : Decidable (legalEff x) := by unfold legalEff;infer_instance

def efficient (ln : I) (p : I × I) (d : I × I × I) :=
  let x := mul p.1 d.2.1
  let y := Width.delta one (expEff x)
  let z := mul d.2.2 (logEff ln y)
  let v := mul p.2 (Width.delta (expEff z) one)
  (x,y,z,v)

theorem efficient_eq (ln p d) : efficient ln p d = computeWeight ln p d := by
  simp only [efficient,computeWeight,expEff,logEff,exp_eq,log_eq,expRange,logRange]

def passesWeight (ln : I) (p : I × I) (d : I × I × I) (a j : Nat) :=
  let (x,y,z,v) := efficient ln p d
  0 < d.1.lo ∧ d.1.lo ≤ d.1.hi ∧ legalEff x ∧
  0 < y.lo ∧ y.lo ≤ y.hi ∧ legalEff z ∧
  permitted v rowWidth rowMagnitude ∧ ((((a >>> (512*j)) % 2^512 : Nat):Int)-S = v.lo)
instance (ln p d a j) : Decidable (passesWeight ln p d a j) := by
  unfold passesWeight; dsimp only;infer_instance

def efficientTest (ln : I) (p : I × I) (ds : List (I × I × I)) (a j : Nat) :=
  match ds[j]? with
  | none => false
  | some d => decide (passesWeight ln p d a j)

theorem quick_ok {ln p ds a j} (h : efficientTest ln p ds a j = true) :
    ∃ d, ds[j]? = some d ∧ validRow ln p d a j := by
  unfold efficientTest at h
  split at h
  · contradiction
  · have v := of_decide_eq_true h
    refine ⟨_,by assumption,?_⟩
    simpa only [passesWeight,efficient_eq,validRow,legalExp,legalEff,count_eq,Block.digit_shift] using v
#print axioms quick_ok
end Joint104.Literal.Upstream

-- Upstream/WeightProof
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem meshPosition {i j} (hi : i < 115) (hj : j < 19) :
    meshPoints[i*19+j]? = (mapped i)[j]? := by
  have e : List.range 115 = List.range i ++ i :: (List.range (115-(i+1))).map (i+1+·) := by
    change List.range 115 = List.range i ++ ([i] ++ (List.range (115-(i+1))).map (i+1+·))
    rw [← List.append_assoc (as:=List.range i) (bs:=[i])
        (cs:=(List.range (115-(i+1))).map (i+1+·)),← List.range_succ,← List.range_add]
    rw [show i+1+(115-(i+1))=115 by omega]
  have d (n : Nat) (hn : n ≤ 115) : ((List.range n).flatMap mapped).length = n*19 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have t := (mesh_valid.2.2 n (List.mem_range.mpr hn)).2.1
      rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,ih (by omega),t,Nat.succ_mul]
  have x := (mesh_valid.2.2 i (List.mem_range.mpr hi)).2.1
  rw [meshPoints,e,List.flatMap_append,List.flatMap_cons,
    List.getElem?_append_right (by rw [d i (by omega)];omega),d i (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)]

def WeightAt (k j : Nat) :=
  ∃ p, meshPoints[1710+k]? = some p ∧ ∃ a, Block.cols[32+k]? = some a ∧
  ∃ d, constants[j]? = some d ∧ validRow Trans.lnTwo p d a j

theorem weightCertificate {k i u a p js}
    (map : 1710+k = i*19+u) (hi : i < 115) (hu : u < 19)
    (e : (mapped i)[u]? = some p) (q : Block.cached[32+k]? = some a)
    (order : List.range 247 = js)
    (h : js.all (efficientTest Trans.lnTwo p (meshConstants Cardinal.xs13 Cardinal.xs19) a) = true) :
    ∀ j < 247, WeightAt k j := by
  rw [← order] at h
  rw [Block.cached_eq] at q
  intro j hj
  refine ⟨p,by rw [map,meshPosition hi hu,e],a,q,?_⟩
  rw [constants,← Cardinal.valid13.1,← Cardinal.valid19.1]
  exact quick_ok (List.all_eq_true.mp h _ (List.mem_range.mpr hj))
#print axioms weightCertificate
end Joint104.Literal.Upstream
