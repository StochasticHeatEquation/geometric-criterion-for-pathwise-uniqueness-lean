import Unified.Joint104.ReduceInput
import Unified.Joint104.CutProgram

-- Upstream/ReduceProof
namespace Joint104.Literal.Upstream
open Fixed Block
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1024

def earlyInputs (bs as' : List (Nat × Nat)) (j : Nat) : List (I × I) :=
  (bs.zip as').map fun t => (leftEntry t.2, rightEntry j t.1)

def earlyCenter (bs as' : List (Nat × Nat)) (j : Nat) : Int :=
  ((earlyInputs bs as' j).map fun p => p.1.lo*p.2.lo).sum

theorem earlyUnbias {bs as' : List (Nat × Nat)} (j : Nat) (l : bs.length = as'.length) :
    earlyCenter bs as' j =
      (Transform.terms j (bs.map Prod.fst) (as'.map Prod.fst)).sum -
      2^239*(Transform.terms j (bs.map Prod.fst) (List.replicate bs.length 1)).sum := by
  induction bs generalizing as' with
  | nil => simp [earlyCenter,earlyInputs,Transform.terms]
  | cons b bs ih =>
    cases as' with
    | nil => simp at l
    | cons a xs =>
      have t := ih (by simpa using l : bs.length = xs.length)
      unfold earlyCenter earlyInputs Transform.terms at *
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,List.length_cons,
        leftEntry,rightEntry,List.replicate_succ,Int.sub_mul,Int.natCast_one,Int.one_mul,Int.mul_add] at t ⊢
      omega

def readWord (x j : Nat) := (x >>> (512*j)) % 2^512

def earlyWord (p q u j : Nat) : Int :=
  (readWord p j:Int) - (u:Int)*2^230 - 2^239*((readWord q j:Int) - 1710*2^230)

theorem earlyExact {as' bs e m f n p q u}
    (a : Left as' e m) (b : Right bs f n)
    (h : Block.dot (bs.map Prod.fst) (as'.map Prod.fst) = p)
    (g : Block.dot (bs.map Prod.fst) (List.replicate 1710 1) = q)
    (s : (as'.map Prod.fst).sum = u) (j) (hj : j < 247) :
    earlyWord p q u j = earlyCenter bs as' j := by
  have t : ∀ v ∈ bs.map Prod.fst, Bound 231 v := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact (b.2 r hr).1
  have x := (Transform.dot_exact (ws:=as'.map Prod.fst) t (by simp [b.1,a.1]) a.2.1 j hj).2
  have y := (Transform.dot_exact (ws:=List.replicate 1710 1) t (by simp [b.1])
    (by simp) j hj).2
  rw [h,s] at x
  rw [g] at y
  simp only [List.sum_replicate_nat,Nat.mul_one] at y
  rw [earlyUnbias j (b.1.trans a.1.symm),b.1]
  unfold earlyWord readWord
  rw [←digit_shift,←digit_shift,x,y]
  omega

def redRadius (e m f n : Nat) : Int := 1710*((e:Int)*n+(m:Int)*f)

def earlyRound (z r : Int) : I := ⟨(z-r)/S, up (z+r) S⟩

def reduceTest (e m f n p q u v j : Nat) : Bool :=
  let w := earlyRound (earlyWord p q u j) (redRadius e m f n)
  decide (permitted w rowWidth rowMagnitude ∧ (readWord v j : Int)-S = w.lo)

/-- All 247 lanes are rounded outward with the same error radius. The lower
endpoints are precisely the signed entries of the specified archive row. -/
def Reduced (as' bs : List (Nat × Nat)) (e m f n i : Nat) : Prop :=
  Left as' e m ∧ Right bs f n ∧ ∃ v, cols[i]? = some v ∧ ∀ j < 247,
    let w := earlyRound (earlyCenter bs as' j) (redRadius e m f n)
    permitted w rowWidth rowMagnitude ∧ (digit v j : Int)-S = w.lo

theorem reductionComplete {as' bs e m f n i p q u v}
    (a : Left as' e m) (b : Right bs f n)
    (h : Block.dot (bs.map Prod.fst) (as'.map Prod.fst) = p)
    (g : Block.dot (bs.map Prod.fst) (List.replicate 1710 1) = q)
    (s : (as'.map Prod.fst).sum = u) (l : cols[i]? = some v)
    (ok : (List.range 247).all (reduceTest e m f n p q u v) = true) :
    Reduced as' bs e m f n i := by
  refine ⟨a,b,v,l,?_⟩
  intro j hj
  have y := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  simp only [reduceTest,decide_eq_true_eq,earlyExact a b h g s j hj] at y
  rw [digit_shift]
  exact y
#print axioms reductionComplete
end Joint104.Literal.Upstream

-- Upstream/EarlyBounds
namespace Joint104.Literal.Upstream
open Fixed
set_option maxHeartbeats 8000000

theorem earlyOutward {z r t : Int} (l : z-r ≤ t) (h : t ≤ z+r) :
    (earlyRound z r).lo*S ≤ t ∧ t ≤ (earlyRound z r).hi*S := by
  unfold earlyRound up S
  dsimp
  omega

/-- Pairing is an equality of lists in mesh order. The values may vary
independently at each occurrence, including when two intervals coincide. -/
def Uses (ps : List Table.Factors) (xs : List (I × I)) :=
  ps.map (fun p => (p.a,p.b)) = xs ∧
    ∀ p ∈ ps, p.a.lo ≤ p.x ∧ p.x ≤ p.a.hi ∧ p.b.lo ≤ p.y ∧ p.y ≤ p.b.hi

theorem earlyFits {as' bs e m f n j ps} (a : Left as' e m) (b : Right bs f n)
    (hj : j < 247) (u : Uses ps (earlyInputs bs as' j)) :
    ∀ p ∈ ps, Table.Fits e m f n p := by
  intro p hp
  have x : (p.a,p.b) ∈ earlyInputs bs as' j := by
    rw [←u.1]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨⟨y,z⟩,hh,hz⟩ := List.mem_map.mp x
  obtain ⟨hy,hw⟩ := List.of_mem_zip hh
  have s := a.2.2 z hw
  have t := (b.2 y hy).2 j hj
  simp only [Prod.mk.injEq] at hz
  rw [hz.1] at s
  rw [hz.2] at t
  obtain ⟨l,h,l',h'⟩ := u.2 p hp
  exact ⟨⟨s.2.2.1,l,h,s.2.2.2,s.2.1⟩,⟨t.2.2.1,l',h',t.2.2.2,t.2.1⟩⟩

theorem reducedEnclosure {as' bs e m f n i} (g : Reduced as' bs e m f n i)
    {j : Nat} (hj : j < 247) {ps} (u : Uses ps (earlyInputs bs as' j)) :
    ∃ v w, Block.cols[i]? = some v ∧ permitted w rowWidth rowMagnitude ∧
      (Block.digit v j : Int)-S = w.lo ∧ w.lo*S ≤ Table.actual ps ∧ Table.actual ps ≤ w.hi*S := by
  obtain ⟨a,b,v,hv,h⟩ := g
  have q := h j hj
  refine ⟨v,_,hv,q.1,q.2,?_⟩
  have z := Table.dot_radius (earlyFits a b hj u)
  have l := congrArg List.length u.1
  simp only [earlyInputs,List.length_map,List.length_zip,b.1,a.1,Nat.min_self] at l
  have t : earlyCenter bs as' j = Table.dot ps := by
    unfold earlyCenter Table.dot
    rw [←u.1,List.map_map]
    rfl
  rw [l,←t] at z
  exact earlyOutward z.1 z.2

#print axioms reducedEnclosure
end Joint104.Literal.Upstream
