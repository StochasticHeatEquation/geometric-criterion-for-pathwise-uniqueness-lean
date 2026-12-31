import Unified.Joint104.CalcLogs
import Unified.Joint104.CalcExps
import Unified.Joint104.CalcNegExps
import Unified.Joint104.CalcArcData
import Unified.Joint104.CalcEntropyData
import Unified.Joint104.Requests

-- Heat
namespace Joint104.Literal.Heat
open Fixed Selection Catalogue Forms Trans
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def includeRow (s : Spec) : Bool :=
  let k := s.choice
  s.family == -1 && ((34 ≤ k && k < 94 && (k-34)%5 < 3) ||
    (94 ≤ k && k < 142 && (k-94)%3 == 2) || (550 ≤ k && k < 564))

def values (ls es ns : List I) (k : Nat) : List (Nat × I) :=
  if k < 94 then
    let i := (k-34)/5
    let x := arg i
    let y := ls[i]?.getD one
    match (k-34)%5 with
    | 0 => [(14,one),(0,-x),(6,one+y)]
    | 1 => [(11,one),(0,-(two*x)),(9,two*(one+y))]
    | _ => [(0,two*(one-y)),(9,-(two*(one/x))),(3,-one),(4,-one)]
  else if k < 142 then
    let i := (k-94)/3
    let z := geom i
    let lam := z*z/(es[i]?.getD one-one-z)
    let s := ns[i]?.getD one*(lam-one+z)
    [(0,lam),(9,-lam),(3,-(divInt s 2)),(4,-(divInt s 2)),(11,-(divInt one 2))]
  else
    let i := k-550+12
    let h := arg i
    let y := ls[i]?.getD one
    if k < 557 then
      let a := -y/(one-h)
      let b := (one-h+h*y)/(h*square (one-h))
      let c := a+b*h
      [(0,c),(9,-c),(16,-b),(3,-(divInt one 2)),(4,-(divInt one 2))]
    else [(16,one),(9,-(one-h*(one-y))),(11,-(divInt h 2))]

def lower (k j : Nat) :=
  let v := values ((List.range 26).map (logGrid ∘ arg)) ((List.range 16).map (expGrid ∘ geom))
    ((List.range 16).map (expGrid ∘ neg ∘ geom)) k
  ((v.lookup j).getD (point 0)).lo

def cached (k j : Nat) :=
  (((values cacheLogs cacheExps cacheNegExps k).lookup j).getD (point 0)).lo

theorem cached_eq : cached = lower := by
  unfold cached lower
  rw [exactLogs,exactExps,exactNegExps]

theorem moment_guard : ∀ i ∈ List.range 16,
    0 < (cacheExps[i]?.getD one-one-geom i).lo := by decide +kernel
end Joint104.Literal.Heat

-- KernelRows
namespace Joint104.Literal.Arc
open Fixed Selection Catalogue Forms
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def indices : List Nat := [9,18,19,27,28,29,36,37,38,39,45,46,47,48,49,54,55,56,57,58,
  59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80]
theorem positive_slopes : slots = indices := by decide +kernel

def angleAt (i : Nat) := (data[i]?.map (fun w => w.2.2)).getD one

def includeRow (s : Spec) : Bool :=
  s.family == -1 && 178 ≤ s.choice && s.choice < 238

def kernelTerms (k : Nat) : List (Nat × I) :=
  if k < 196 then
    let z := zval (k-178)
    let l := Supplement.l
    let h := two*l/(l*l+z*z)
    [(6,one),(5,-h),(0,-((two*angleAt (k-178)-h*z)/piGrid))]
  else
    let i := indices[k-196]?.getD 0
    let b := bval (i/9)
    let x := xval (i%9)
    let s := slope b x
    let v := (two*(b*angleAt (18+i%9)+x/(one+x*x))-s*x*Supplement.l)/piGrid
    [(14,one),(6,b),(5,-s),(0,-v)]

def lower (k j : Nat) := (((kernelTerms k).lookup j).getD (point 0)).lo
end Joint104.Literal.Arc

-- FixedForms
namespace Joint104.Literal.Pool
open Selection

def fixed (s : Spec) := s.family == -1 && s.choice < 767

def lower (s : Spec) (j : Nat) :=
  if Forms.casesOf s then Forms.lower s.choice j
  else if Supplement.includeRow s then Supplement.lower s.choice j
  else if Heat.includeRow s then Heat.lower s.choice j
  else Arc.lower s.choice j

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem partition (s : Spec) :
    (fixed s).toNat = (Forms.casesOf s).toNat + (Supplement.includeRow s).toNat +
    (Heat.includeRow s).toNat + (Arc.includeRow s).toNat := by
  by_cases f : s.family = -1
  · by_cases h : s.choice < 767
    · let sample (k : Nat) : Spec := ⟨0,0,-1,k,0,0⟩
      have a : ∀ k ∈ List.range 767,
          (fixed (sample k)).toNat = (Forms.casesOf (sample k)).toNat +
          (Supplement.includeRow (sample k)).toNat + (Heat.includeRow (sample k)).toNat +
          (Arc.includeRow (sample k)).toNat := by decide +kernel
      simpa only [fixed,Forms.casesOf,Supplement.includeRow,Heat.includeRow,Arc.includeRow,
        sample,f] using a s.choice (List.mem_range.mpr h)
    · simp [fixed,Forms.casesOf,Supplement.includeRow,Heat.includeRow,Arc.includeRow,
        h,show ¬ s.choice < 34 by omega,show ¬ s.choice < 94 by omega,
        show ¬ s.choice < 142 by omega,show ¬ s.choice < 178 by omega,
        show ¬ s.choice < 238 by omega,show ¬ s.choice < 256 by omega,
        show ¬ s.choice < 380 by omega,show ¬ s.choice < 450 by omega,
        show ¬ s.choice < 550 by omega,show ¬ s.choice < 564 by omega]
  · simp [fixed,Forms.casesOf,Supplement.includeRow,Heat.includeRow,Arc.includeRow,show (s.family == -1) = false from beq_eq_false_iff_ne.mpr f]
end Joint104.Literal.Pool

-- Entropy
namespace Joint104.Literal.Entropy
open Fixed Selection
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def includeRow (s : Spec) : Bool :=
  s.family == -1 && 767 ≤ s.choice && s.choice < 888

def upper (x y : I) : I := ⟨max x.lo y.lo,max x.hi y.hi⟩

def terms (ls : List I) (s : Spec) : List (Nat × I) :=
  match Joint104.Angular.edges[s.box]? with
  | none | some none => []
  | some (some (lo,hi)) =>
    let a := divInt (point lo) 1000
    let b := divInt (point hi) 1000
    let i := (s.choice-767)/11 + 11
    let k := (s.choice-767)%11
    let t := value i
    let z := ls[i]?.getD one
    let j := upper (a*z) (b*z)
    let c := upper (one-a+a/t) (one-b+b/t)
    [(0,one-ls[k]?.getD one-divInt j 2),(1,-(one/value k)),
     (4,-(divInt (one-a) 2)),(3,-(divInt c 2))]

def lower (s : Spec) (j : Nat) :=
  (((terms ((List.range 22).map (Trans.logGrid ∘ value)) s).lookup j).getD (point 0)).lo

def cached (s : Spec) (j : Nat) :=
  (((terms logs s).lookup j).getD (point 0)).lo

theorem cached_eq : cached = lower := by
  unfold cached lower
  rw [logs_exact.1]
end Joint104.Literal.Entropy

#print axioms Joint104.Literal.Pool.partition
#print axioms Joint104.Literal.Arc.verified
#print axioms Joint104.Literal.Entropy.cached_eq
#print axioms Joint104.Literal.Heat.cached_eq
