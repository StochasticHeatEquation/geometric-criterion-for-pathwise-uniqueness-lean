import Unified.Joint104.FieldMatrix
import Unified.Joint104.ExpDeck
namespace Joint104.Literal.Width
open Fixed
/-- The first 50 panels end at 1/2. Both entries are numerators over d. -/
structure Span where
  a : Nat
  b : Nat
  d : Nat

def span (p : Nat) : Span :=
  if p < 50 then
    let d := 2^(31+p)
    ⟨2*3^p,min (3^(p+1)) (d/2),d⟩
  else ⟨p-45,p-44,10⟩

def validSpan (p : Nat) :=
  let s := span p
  let t := span (p+1)
  decide (0 < s.a ∧ s.a < s.b ∧ s.b ≤ s.d ∧
    (if p < 54 then s.b*t.d = t.a*s.d else s.b = s.d) ∧
    (if p < 50 then 2*s.a < s.d ∧ 2*s.b = min (3*s.a) s.d else True))

theorem panelSequence : (span 0).a * 2^30 = (span 0).d ∧
    ∀ p < 55, validSpan p = true := by
  have h : (List.range 55).all validSpan = true := by decide +kernel
  exact ⟨rfl,by simpa only [List.all_eq_true,List.mem_range] using h⟩

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def choose (i : Nat) := fact 19 / (fact i * fact (19-i))

def powerRow (x : I) : Nat → List I
  | 0 => []
  | 1 => [one]
  | n+2 => let r := powerRow x (n+1); mul (r.headD one) x :: r

def basis (x : I) := ((powerRow x 20).reverse.zip (powerRow (delta one x) 20)).zipIdx.map
  fun t => mul (mul (point (choose t.2)) t.1.1) t.1.2

end Joint104.Literal.Width

-- Upstream/Shifts
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def permitted (x : I) (e m : Int) :=
  x.lo ≤ x.hi ∧ x.hi - x.lo ≤ e ∧ -m ≤ x.lo ∧ x.hi ≤ m

instance (x e m) : Decidable (permitted x e m) := by unfold permitted; infer_instance
def amplitudeNode (p : Nat) (x : I) :=
  let r := Width.span p
  Width.atNode r.a r.b r.d x

def productsFrom (x q : I) : Nat → List I
  | 0 => []
  | 1 => [q]
  | n+2 =>
    let v := productsFrom x q (n+1)
    mul (v.headD q) x :: v

def shiftTerms (v h : I) :=
  let u := Width.delta one v
  let z := mul v h
  let d := add u z
  let invD := divide one d
  let a := mul u invD
  let b := mul z invD
  let q := (Width.powerRow invD 7).headD one
  let xs := productsFrom a q 20
  let ys := (Width.powerRow b 20).reverse
  let terms := (xs.zip ys).zipIdx.map fun t =>
    mul (mul t.1.1 t.1.2) (Fixed.point (Width.choose t.2))
  (d,terms)

def readAt (k : Nat) (rows : List Block.Slice) :=
  rows.map fun r => r.ws[k]?.map Int.ofNat

def shiftBounds (e m : Nat) (v h : I) (xs : List (Option Int)) :=
  let d := (shiftTerms v h).1
  let ts := (shiftTerms v h).2
  0 < v.lo ∧ v.lo ≤ v.hi ∧ v.hi < S ∧
  0 < h.lo ∧ h.lo ≤ h.hi ∧ 0 < d.lo ∧ d.lo ≤ d.hi ∧
  ts.length = 20 ∧ xs = ts.map (fun (x : I) => some x.lo) ∧
  ts.all (fun x => decide (permitted x e m ∧ 0 ≤ x.lo)) = true

instance (e m v h xs) : Decidable (shiftBounds e m v h xs) := by
  unfold shiftBounds;dsimp only;infer_instance

def shiftTest (p node e m : Nat) (rs : List Block.Slice) (k : Nat) :=
  match Cardinal.xs22[node]?,exps[k]? with
  | some x,some h => decide (shiftBounds e m (amplitudeNode p x) h (readAt k rs))
  | _,_ => false

def ShiftAt (p node e m : Nat) (rs : List Block.Slice) (k : Nat) :=
  ∃ x t, (Cardinal.nodes 22)[node]? = some x ∧ times507[k]? = some t ∧
    shiftBounds e m (amplitudeNode p x) (Trans.expGrid t) (readAt k rs)

theorem shift_ok {p node e m rs k} (q : shiftTest p node e m rs k = true) :
    ShiftAt p node e m rs k := by
  unfold shiftTest at q
  split at q
  · rename_i x h g f
    rw [←exponentDeck.2.1,List.getElem?_map] at f
    obtain ⟨t,b,rfl⟩ := Option.map_eq_some_iff.mp f
    exact ⟨x,t,by rw [←Cardinal.valid22.1,g],b,of_decide_eq_true q⟩
  · contradiction

theorem shiftEntries {e m v h k rs} (g : shiftBounds e m v h (readAt k rs))
    {j} (hj : j < 20) : ∃ (s : Block.Slice) (w : Nat) (z : I), rs[j]? = some s ∧ s.ws[k]? = some w ∧
    (shiftTerms v h).2[j]? = some z ∧ (w:Int) = z.lo ∧ 0 ≤ z.lo ∧
    z.lo ≤ z.hi ∧ z.hi-z.lo ≤ (e:Int) ∧ z.hi ≤ (m:Int) := by
  obtain ⟨_,_,_,_,_,_,_,hl,eq,test⟩ := g
  have hz : j < (shiftTerms v h).2.length := by omega
  have hr : j < rs.length := by
    have a := congrArg List.length eq
    simp only [readAt,List.length_map] at a
    omega
  have d := congrArg (fun a => a[j]?) eq
  simp only [readAt,List.getElem?_map,List.getElem?_eq_getElem hr,List.getElem?_eq_getElem hz,
    Option.map_some,Option.some.injEq] at d
  obtain ⟨w,hw,hz'⟩ := Option.map_eq_some_iff.mp d
  have b := of_decide_eq_true (List.all_eq_true.mp test _ (List.getElem_mem hz))
  exact ⟨_,w,_,List.getElem?_eq_getElem hr,hw,List.getElem?_eq_getElem hz,hz',
    b.2,b.1.1,b.1.2.1,b.1.2.2.2⟩
#print axioms shiftEntries
end Joint104.Literal.Upstream
