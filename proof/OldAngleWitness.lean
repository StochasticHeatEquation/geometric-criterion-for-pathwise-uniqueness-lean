import OldAngleRawNodes

noncomputable section
namespace L29Grid.OldAngleSemantic
open Real MeasureTheory Theory05 Theory05.Universal Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Literal old ScanGrid aggregation in the ordinary node representation.
Only symbolic algebra is needed, since the list entries are the actual old
P/Q pairs. No angular row or knot is recomputed. -/
def legacyWeight (f : Nat → Nat) (b v : Nat) :=
  let u := (v*2^30+2^b-1)/2^b
  let i := u/131072
  let r := u%131072
  (131072-r)*f i + r*f (min (i+1) 8192)
def legacyTrap (ws : List Nat) := 2*ws.sum-ws.headD 0-ws.getLastD 0
def legacyGreatest (xs : List Nat) := xs.foldl max 0
def legacyReflected (xs : List Nat) :=
  legacyGreatest (List.zipWith (· + ·) xs xs.reverse)
def legacyAtShift (d : Nat) (s : Int) (p : Triple Interval) :=
  let ceil := fun x => -(-(x*2^57)/2^d)
  let b := if s < 0 then p.b.lo*2^57/2^d else ceil p.b.hi
  ceil p.a.hi + s*(b+s*ceil p.c.hi)
def legacyValues (d : Nat) (ps : List Node) (s : Int) :=
  ps.map fun z => (max (legacyAtShift d s z.1) (legacyAtShift d s z.2)).toNat
def legacyResult (x : Table.Angle) (m : Nat) (ps : List Node) (f : Nat → Nat) : Prop :=
  let d := Table.degree m ps
  let vs := (List.range (2*m+1)).map fun (i : Nat) => legacyValues d ps ((i:Int)-m)
  let peak := legacyGreatest (vs.map legacyGreatest)
  let b := bits peak
  0 < x.ad ∧ if x.j*peak = 0 then
    x.a*2^281 = x.ad*2^d*peak ∧ x.s = 0
  else
    x.a*2^281 = x.ad*2^d*2^b ∧
    x.s = legacyReflected (vs.map fun row => legacyTrap (row.map (legacyWeight f b)))

theorem legacyResult_exact (x : Table.Angle) (m : Nat) (ps : List Node) (f : Nat → Nat) :
    legacyResult x m ps f ↔ Table.result x m ps f := Iff.rfl

/-- The common old radius agrees with the original real parameter condition
after lifting the exact old rational guard (L60's disjoint key bridge). -/
theorem radius_exact {k : L29Grid.Key} {j : ℕ} :
    general_radius j (L29Grid.param k j) =
      (if L29Grid.active k j then 112 else 0) := by
  classical
  by_cases h : 0 < (k.b:ℝ) ∧ 0 < j <;>
    simp [general_radius,L29Grid.active,L29Grid.param,L29Grid.Key.bare,h]

theorem grid_mesh {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) (a n : ℕ) :
    mesh (sampleAt e a) ((List.range' (a+1) n).map (sampleAt e)) ∧
    (((List.range' (a+1) n).map (sampleAt e)).getLastD (sampleAt e a)).t =
      ((a+n:ℕ):ℝ)/128 := by
  induction n generalizing a with
  | zero => simp [mesh,sampleAt_t]
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.getLastD_cons,mesh]
    have h := ih (a+1)
    refine ⟨⟨?_,h.1⟩,?_⟩
    · rw [sampleAt_t,sampleAt_t]
      push_cast
      ring
    · rw [h.2,show a+1+n=a+n.succ by omega]

theorem grid_list {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) :
    (List.range (e.count.toNat+1)).map (sampleAt e) =
      sampleAt e 0 :: (List.range' 1 e.count.toNat).map (sampleAt e) := by
  rw [List.range_eq_range',List.range'_succ,List.map_cons]

/-- The exact old Evaluated proof needs only these structural fields after
translation of the old integer types: original key, scalar/Least/operand,
domain for each point and whole cell, old checked sqrt and count Extent.
The resulting Witness uses literally those original sampled nodes. -/
structure LegacyRowChecks {k : L29Grid.Key} {x : Table.Angle}
    (g : RawKey k) (e : Extent g x.j) (eps : ℚ) where
  f : ℕ → ℕ
  w : -1 < (k.w : ℝ)
  l : 0 < k.bare.lam
  b : 0 ≤ k.bare.b
  b' : k.bare.b < 1
  epsilon : 0 ≤ (eps : ℝ)
  guard : L29Grid.active k x.j →
    D k.bare/(4*112^2*(1-k.bare.b)) ≤ (eps:ℝ)
  betaPos : 0 < (Unified.Theory07.Grid.Fixed.add Unified.Theory07.Grid.Fixed.one (betaI x.j)).lo
  nodeDom : ∀ i ≤ e.count.toNat, 0 < (rawDen g.w (rawPoint i)).lo
  cellDom : ∀ i ≤ e.count.toNat, 0 < (rawDen g.w (rawCell i)).lo
  powers : 0 < x.j → ∀ i ≤ 8192, meets x.j i (f i)
  result : legacyResult x (general_radius x.j (L29Grid.param k x.j))
    ((List.range (e.count.toNat+1)).map (legacyNode e)) f
  scalar : Table.Scalar x

def witness_of_old_rows {k : L29Grid.Key} {x : Table.Angle}
    {g : RawKey k} {e : Extent g x.j} {eps : ℚ} (h : LegacyRowChecks g e eps) :
    Witness k x eps := by
  let a := sampleAt e 0
  let as := (List.range' 1 e.count.toNat).map (sampleAt e)
  let eqs := grid_list e
  have hg := grid_mesh e 0 e.count.toNat
  have ht : (as.getLastD a).t = (e.count.toNat:ℝ)/128 := by
    simpa only [a,as,Nat.zero_add] using hg.2
  refine ⟨a,as,h.f,h.w,h.l,h.b,h.b',h.epsilon,h.guard,?_,?_,?_,?_,h.powers,?_,h.scalar⟩
  · intro b hb
    change b ∈ sampleAt e 0 :: (List.range' 1 e.count.toNat).map (sampleAt e) at hb
    rw [←eqs] at hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
    exact sampleAt_sound e i h.betaPos (h.nodeDom i hi') (h.cellDom i hi')
  · exact hg.1
  · simp [a,sampleAt_t]
  · rw [ht]
    exact extent_cutoff e h.l h.b h.b'
  · change Table.result x (general_radius x.j (L29Grid.param k x.j))
      ((sampleAt e 0 :: (List.range' 1 e.count.toNat).map (sampleAt e)).map Sample.q) h.f
    rw [←eqs,List.map_map]
    have same : Sample.q ∘ sampleAt e = legacyNode e := by funext i; exact sampleAt_exact e i
    rw [same]
    exact (legacyResult_exact ..).mp h.result

theorem endpoint_of_old_rows {k : L29Grid.Key} {x : Table.Angle}
    {g : RawKey k} {e : Extent g x.j} {eps : ℚ} (h : LegacyRowChecks g e eps) :
    SHEUnified.Group24.R7Shift.Endpoint k.a k.B k.l k.b k.w (L29Grid.index x.j) (L29Grid.N x) eps :=
  endpoint_of_old_samples (witness_of_old_rows h)

#print axioms legacyResult_exact
#print axioms grid_mesh
#print axioms witness_of_old_rows
#print axioms endpoint_of_old_rows
end L29Grid.OldAngleSemantic
