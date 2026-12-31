import Unified.Joint104.ControlPack
import Unified.Joint104.AllData

-- Attained
namespace Joint104.Literal.Width

def rawColumn (xs : List Nat) (h j : Nat) :=
  let offset := h*4940/60
  let tail := xs.drop offset
  (List.range 247).map fun k =>
    Table.atIndex tail (h*4940%60 + k*20+j) * 2^174

theorem rawColumn_eq (xs : List Nat) (h j : Nat) :
    rawColumn xs h j =
      (List.range 247).map (fun k => Table.atIndex xs (h*4940+k*20+j) * 2^174) := by
  unfold rawColumn
  apply List.map_congr_left
  intro k _
  dsimp only [Table.atIndex]
  rw [List.getElem?_drop]
  rw [show h*4940/60 + (h*4940%60+k*20+j)/60 = (h*4940+k*20+j)/60 by omega,
      show (h*4940%60+k*20+j)%60 = (h*4940+k*20+j)%60 by omega]

end Joint104.Literal.Width

-- Upstream/Stride
namespace Joint104.Literal.ControlPack
open Block
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def cell (s a x q : Nat) :=
  ((a >>> s) % 2^512) + 2^237 ==
    (((x ^^^ Lanes.mask) >>> q) % 2^64)*2^174 + 2^230
def compare20 (s : Nat) : List Nat → List Nat → Nat → Bool
  | [],_,_ => true
  | _::_,[],_ => false
  | a::as',x::xs,q => cell s a x q &&
    if Nat.ble 2560 q then compare20 s as' xs (Nat.sub q 2560)
    else compare20 s as' (x::xs) (Nat.add q 1280)
def byJ (h i j : Nat) (xs vs : List Nat) :=
  let p := h*4940+j
  compare20 ((22*i+h)*512) vs (xs.drop (p/60)) (64*(p%60))
def byH (xs : List Nat) (v : List (List Nat)) (i h : Nat) :=
  v.zipIdx.all (fun u => byJ h i u.2 xs u.1)

theorem cell_ok {i a x q} (s : cell (i*512) a x (64*q) = true) :
    decode a i = Table.entry x q * 2^174 := by
  exact same_iff (i:=i) (a:=a) (x:=x) (q:=q) s
theorem series {i row xs q} (hq : q < 60)
    (e : compare20 (i*512) row xs (64*q) = true)
    (j : Nat) (hj : j < row.length) :
    decode row[j] i = Table.atIndex xs (q+j*20) * 2^174 := by
  induction row generalizing xs q j with
  | nil => simp at hj
  | cons a as' ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [compare20,Bool.and_eq_true,Nat.ble_eq] at e
      cases j with
      | zero =>
        rw [List.getElem_cons_zero,Nat.zero_mul,Nat.add_zero,Table.atIndex,Nat.div_eq_of_lt hq,
            Nat.mod_eq_of_lt hq,List.getElem?_cons_zero,Option.getD_some]
        exact cell_ok e.1
      | succ j =>
        rw [List.getElem_cons_succ]
        by_cases u : 2560 ≤ 64*q
        · rw [ite_eq_left u,show Nat.sub (64*q) 2560 = 64*(q+20-60) from
            (show 64*q-2560=64*(q+20-60) by omega)] at e
          rw [pop _ _ _ (by omega),show q+j.succ*20-60=q+20-60+j*20 by omega]
          exact ih (by omega) e.2 _ (by simpa using hj)
        · rw [ite_eq_right u,show Nat.add (64*q) 1280 = 64*(q+20) from
            (show 64*q+1280=64*(q+20) by omega)] at e
          rw [show q+j.succ*20=q+20+j*20 by omega]
          exact ih (by omega) e.2 _ (by simpa using hj)

theorem point {h i j xs vs} (g : byJ h i j xs vs = true) {k} (hk : k < vs.length) :
    decode vs[k] (22*i+h) = Table.atIndex xs (h*4940+k*20+j) * 2^174 := by
  have eq := series (q:=(h*4940+j)%60) (by omega) g k hk
  rw [Table.atIndex,List.getElem?_drop] at eq
  rw [eq,Table.atIndex,show (h*4940+j)/60+((h*4940+j)%60+k*20)/60=(h*4940+k*20+j)/60 by omega,
      show ((h*4940+j)%60+k*20)%60=(h*4940+k*20+j)%60 by omega]

def source (xs : List Nat) (v : List (List Nat)) (i : Nat) :=
  ∀ h < 22, byH xs v i h = true

theorem joinSource {xs v i} (a : (List.range 22).all (byH xs v i) = true) : source xs v i := by
  simpa only [source,List.all_eq_true,List.mem_range] using a
#print axioms point
end Joint104.Literal.ControlPack

-- Upstream/Source

namespace Joint104.Literal.ControlPack
open Block Width
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

def prepared (a : List (List Nat)) :=
  a.length == 20 && a.all (fun v => v.length == 247 && v.all (small 231))

def Input (p : Nat) (a : List (List Nat)) :=
  prepared a = true ∧
  ∀ i < 5, source (Table.panels[p+i]?.getD []) a i

theorem extent {p a} (g : Input p a) : a.length = 20 ∧
    ∀ v ∈ a, v.length = 247 ∧ Ready v := by
  have h := g.1
  simp only [prepared,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine ⟨h.1,fun v hv => ⟨(h.2 v hv).1,?_⟩⟩
  exact fun z hz => bound (by decide) ((h.2 v hv).2 _ hz)

theorem fromRaw {p a} (g : Input p a) {i h j} (hi : i < 5)
    (hh : h < 22) (hj : j < a.length) :
    readRow (22*i+h) a[j] = rawColumn (Table.panels[p+i]?.getD []) h j := by
  have chk := List.all_eq_true.mp (g.2 i hi h hh) (a[j],j)
      (by simp [List.mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem hj])
  have d := ((extent g).2 a[j] (List.getElem_mem _)).1
  rw [rawColumn_eq]
  apply List.ext_getElem
  · rw [readRow,List.length_map,List.length_map,List.length_range,d]
  · intro k hk ht
    have h' : k < a[j].length := by simpa only [readRow,List.length_map] using hk
    simp only [readRow,List.getElem_map,List.getElem_map,List.getElem_range]
    exact point (vs:=a[j]) (j:=j) chk h'

#print axioms fromRaw
end Joint104.Literal.ControlPack

-- Upstream/Join
namespace Joint104.Literal.ControlPack
open Width

theorem append_ok {α} {p : α → Bool} {xs ys}
    (a : List.all xs p = true) (b : List.all ys p = true) :
    (xs ++ ys).all p = true := by
  rw [List.all_append,a,b]; rfl

end Joint104.Literal.ControlPack

-- Upstream/Bind
namespace Joint104.Literal.ControlPack

theorem bindSource {xs v i ns} (order : List.range 22 = ns)
    (h : ns.all (byH xs v i) = true) : source xs v i := by
  apply joinSource
  rw [order,h]
end Joint104.Literal.ControlPack
