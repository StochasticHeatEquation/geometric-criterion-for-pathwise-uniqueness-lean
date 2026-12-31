import Unified.Joint104.OriginAt
import Unified.Joint104.ExactRadii

namespace Joint104.Product
open Literal Literal.Fixed Literal.Upstream Literal.Block
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

def peak (n : Nat) (f : Nat → Nat) := ((List.range n).map f).foldr max 0

theorem peakBound {n m : Nat} {f : Nat → Nat} (h : ∀ i < n, f i ≤ m) : peak n f ≤ m := by
  have all : ∀ x ∈ (List.range n).map f, x ≤ m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact h i (List.mem_range.mp hi)
  unfold peak
  generalize (List.range n).map f = xs at *
  induction xs with
  | nil => exact Nat.zero_le m
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.max_le]
    exact ⟨all x (by simp),ih (fun y hy => all y (List.mem_cons_of_mem x hy))⟩

def spread (z : I) := (z.hi-z.lo).toNat
def magnitude (z : I) := max z.lo.natAbs z.hi.natAbs

theorem scale {e m : Nat} {z} (h : permitted z e m) :
    spread z ≤ e ∧ magnitude z ≤ m := by
  unfold spread magnitude
  unfold permitted at h
  omega

def hInterval (i v k l : Nat) : I :=
  let x := ((Cardinal.nodes 22)[v]?).getD one
  let t := times507[l]?.getD one
  ((shiftTerms (amplitudeNode i x) (Trans.expGrid t)).2[k]?).getD one

noncomputable def wInterval (l j : Nat) : I :=
  if l < 32 then
    earlyRound (earlyCenter reductionData (earlyMatrix[l]?.getD []) j)
      (redRadius lagWidth lagMag redWidth redMag)
  else
    let p := meshPoints[1710+(l-32)]?.getD (one,one)
    let d := constants[j]?.getD (one,one,one)
    (computeWeight Trans.lnTwo p d).2.2.2

theorem hIntervalAt {i v k l p s} (h : HFactor i v k l p s) :
    permitted (hInterval i v k l) p.e p.m ∧
    ∃ w, s.ws[l]? = some w ∧ (w:Int) = (hInterval i v k l).lo := by
  obtain ⟨x,t,w,z,hx,ht,hw,_,_,_,_,_,_,_,hz,eq,pos,ord,wid,mag⟩ := h
  simp only [hInterval,hx,ht,Option.getD_some,hz]
  exact ⟨⟨ord,wid,by omega,mag⟩,w,hw,eq⟩

def hMax (i : Nat) (f : I → Nat) :=
  peak 22 fun v => peak 20 fun k => peak 507 fun l => f (hInterval i v k l)

noncomputable def wMax (f : I → Nat) :=
  peak 507 fun l => peak 247 fun j => f (wInterval l j)

noncomputable def exactError (i : Nat) :=
  radius (hMax i spread) (hMax i magnitude) (wMax spread) (wMax magnitude)

theorem errorLe {i} {p : Panel}
    (a : ∀ v < 22, ∀ k < 20, ∀ l < 507, permitted (hInterval i v k l) p.e p.m)
    (b : ∀ l < 507, ∀ j < 247, permitted (wInterval l j) p.f p.n) :
    exactError i ≤ radius p.e p.m p.f p.n := by
  have e : hMax i spread ≤ p.e :=
    peakBound fun v hv => peakBound fun k hk => peakBound fun l hl => (scale (a v hv k hk l hl)).1
  have m : hMax i magnitude ≤ p.m :=
    peakBound fun v hv => peakBound fun k hk => peakBound fun l hl => (scale (a v hv k hk l hl)).2
  have f : wMax spread ≤ p.f :=
    peakBound fun l hl => peakBound fun j hj => (scale (b l hl j hj)).1
  have n : wMax magnitude ≤ p.n :=
    peakBound fun l hl => peakBound fun j hj => (scale (b l hl j hj)).2
  exact Nat.mul_le_mul_left 507 (Nat.add_le_add (Nat.mul_le_mul e n) (Nat.mul_le_mul m f))

#print axioms errorLe
#print axioms hIntervalAt
end Joint104.Product

namespace Joint104.Product
open Literal Literal.Fixed Literal.Upstream Literal.Block

noncomputable def centerTerms (i v k j : Nat) :=
  (List.range 507).map (fun l => (hInterval i v k l).lo * (wInterval l j).lo)

theorem sameTerms {i v k j} {ws : List Nat} (len : ws.length = 507)
    (atWord : ∀ l < 507, ∃ a b : Nat, ws[l]? = some a ∧ cols[l]? = some b ∧
      (a:Int) = (hInterval i v k l).lo ∧ (digit b j:Int)-S = (wInterval l j).lo) :
    terms j cols ws = centerTerms i v k j := by
  apply List.ext_getElem?
  intro l
  by_cases h : l < 507
  · obtain ⟨a,b,ha,hb,x,y⟩ := atWord l h
    have t : (cols.zip ws)[l]? = some (b,a) := List.getElem?_zip_eq_some.mpr ⟨hb,ha⟩
    have g : (List.range 507)[l]? = some l := by
      rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_range]
    change (digit b j:Int)-2^224 = _ at y
    simp only [terms,centerTerms,List.getElem?_map,t,g,Option.map_some,x,y]
  · have lt : (terms j cols ws).length ≤ l := by
      rw [terms,List.length_map,List.length_zip,len]
      omega
    have rt : (centerTerms i v k j).length ≤ l := by
      rw [centerTerms,List.length_map,List.length_range]
      omega
    rw [List.getElem?_eq_none lt,List.getElem?_eq_none rt]

#print axioms sameTerms
end Joint104.Product
