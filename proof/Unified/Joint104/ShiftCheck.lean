import Unified.Joint104.PositiveShift

namespace Joint104.Literal.Upstream
open Fixed

def Agree (e m : Nat) (v h : I) (ws : List (List Nat)) : Prop :=
  let z := pShift (fromI v) (fromI h)
  let ts := z.2.map toI
  0 < v.lo ∧ v.lo ≤ v.hi ∧ v.hi < S ∧ 0 < h.lo ∧ h.lo ≤ h.hi ∧
  0 < (toI z.1).lo ∧ (toI z.1).lo ≤ (toI z.1).hi ∧
  ts.length = 20 ∧
  ws.map (fun w => w.head?.map Int.ofNat) = ts.map (fun x => some x.lo) ∧
  ts.all (fun x => decide (permitted x e m ∧ 0 ≤ x.lo)) = true

instance (e m v h ws) : Decidable (Agree e m v h ws) := by
  unfold Agree
  dsimp only
  infer_instance

theorem restore {e m v h ws} (a : Agree e m v h ws) :
    shiftBounds e m v h (ws.map fun w => w.head?.map Int.ofNat) := by
  obtain ⟨vl,vo,vu,hl,ho,b⟩ := a
  have u : (fromI v).2 ≤ U := by
    change v.hi.toNat ≤ 2^224
    unfold S at vu
    omega
  have mono : (fromI v).1 ≤ (fromI v).2 := Int.toNat_le_toNat vo
  have eq := pShift_ok (fromI h) u mono
  rw [to_fromI (Int.le_of_lt vl) vo,to_fromI (Int.le_of_lt hl) ho] at eq
  unfold shiftBounds
  rw [eq]
  exact ⟨vl,vo,vu,hl,ho,b⟩

def sweep (e m : Nat) (v : I) : List I → List (List Nat) → Bool
  | [], ws => ws.all List.isEmpty
  | h :: hs, ws => decide (Agree e m v h ws) && sweep e m v hs (ws.map List.tail)

theorem sweepAt {e m v hs ws} (c : sweep e m v hs ws = true)
    {i : Nat} {h} (hi : hs[i]? = some h) :
    shiftBounds e m v h (ws.map fun w => w[i]?.map Int.ofNat) := by
  induction hs generalizing ws i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [sweep,Bool.and_eq_true,decide_eq_true_eq] at c
    cases i with
    | zero =>
      simp at hi
      subst x
      simpa only [List.head?_eq_getElem?] using restore c.1
    | succ i =>
      have h' := ih c.2 (i := i) (by simpa using hi)
      simpa only [List.map_map,Function.comp_def,List.getElem?_tail] using h'

def recompute (p node e m : Nat) (rs : List Block.Slice) :=
  match Cardinal.xs22[node]? with
  | none => false
  | some x => sweep e m (amplitudeNode p x) exps (rs.map Block.Slice.ws)

theorem shifted {p node e m rs} (a : recompute p node e m rs = true) {k : Nat} (hk : k < 507) :
    ShiftAt p node e m rs k := by
  cases hx : Cardinal.xs22[node]? with
  | none => simp [recompute,hx] at a
  | some x =>
    simp only [recompute,hx] at a
    have hk' : k < exps.length := by rw [exponentDeck.1]; exact hk
    have h := List.getElem?_eq_getElem hk'
    have pass := sweepAt a h
    have mapped := (congrArg (fun l : List I => l[k]?) exponentDeck.2.1).trans h
    simp only [List.getElem?_map] at mapped
    obtain ⟨t,b,eq⟩ := Option.map_eq_some_iff.mp mapped
    refine ⟨x,t,by rw [←Cardinal.valid22.1,hx],b,?_⟩
    rw [eq]
    simpa only [readAt,List.map_map,Function.comp_def] using pass

#print axioms shifted
end Joint104.Literal.Upstream
