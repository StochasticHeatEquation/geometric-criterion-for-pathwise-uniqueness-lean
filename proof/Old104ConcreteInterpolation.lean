import Old104ConcreteBasis
noncomputable section
namespace Old104Adapter
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Unified.Local19
open Joint104.Literal.Cardinal
open Old104Semantic
set_option maxRecDepth 2048
set_option maxHeartbeats 450000

def normalized {n : ℕ} (i : Fin n) : ℝ := (1-Real.cos (angle n i))/2

def oldFactors (x : OldI) (ys : List OldI) :=
  ys.foldl (fun a y => Joint104.Literal.Fixed.mul a (Joint104.Literal.Width.delta x y))
    Joint104.Literal.Fixed.one

theorem fold_toI (x a : OldI) (ys : List OldI) :
    toI (ys.foldl (fun a y => Joint104.Literal.Fixed.mul a (Joint104.Literal.Width.delta x y)) a) =
      (ys.map toI).foldl (fun a y => mul a (legacyDelta (toI x) y)) (toI a) := by
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih,mul_eq]
    unfold Joint104.Literal.Width.delta legacyDelta
    rw [add_eq,neg_eq]

theorem oldFactors_eq (x : OldI) (ys : List OldI) :
    toI (oldFactors x ys) = legacyFactors (toI x) (ys.map toI) := by
  unfold oldFactors legacyFactors
  rw [fold_toI,one_eq]

def oldCardPair (xs : List OldI) (z : OldI) (i : ℕ) :=
  let x := atI xs i
  let ys := other xs i
  let a := oldFactors z ys
  let b := oldFactors x ys
  (decide (b.hi < 0 ∨ 0 < b.lo),Joint104.Literal.Fixed.mul a (reciprocal b))

theorem old_card_pair (xs : List OldI) (z : OldI) (i : ℕ) (hi : i < xs.length) :
    ((Joint104.Control.cardinalAt xs z)[i]?.getD (false,Joint104.Literal.Fixed.point 0)) =
      oldCardPair xs z i := by
  unfold Joint104.Control.cardinalAt oldCardPair oldFactors
  have h : i < (List.range xs.length).length := by simpa
  rw [List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,List.getElem_range]

/-- Actual old normalized interpolation ratio, using exact Boolean
    separation check carried by PositiveSource.interpolation. -/
theorem old_cardinalAt_mem {n : ℕ} (i : Fin n) {z : OldI} {Z : ℝ}
    (hz : inside (toI z) Z)
    (ok : ((Joint104.Control.cardinalAt (nodes n) z)[i.val]?.getD
      (false,Joint104.Literal.Fixed.point 0)).1 = true) :
    inside (toI (((Joint104.Control.cardinalAt (nodes n) z)[i.val]?.getD
      (false,Joint104.Literal.Fixed.point 0)).2))
      (((CertConversion.other i).map (fun j => Z-normalized j)).prod /
       ((CertConversion.other i).map (fun j => normalized i-normalized j)).prod) := by
  have hi : i.val < (nodes n).length := by simp [nodes]
  rw [old_card_pair _ _ _ hi] at ok ⊢
  unfold oldCardPair at ok ⊢
  dsimp only at ok ⊢
  rw [old_at_node] at ok ⊢
  rw [mul_eq,old_recip_eq,oldFactors_eq,oldFactors_eq,old_other_eq,List.map_map,Function.comp_def]
  have hs := of_decide_eq_true ok
  have hs' : (legacyFactors (toI (node n i.val)) ((CertConversion.other i).map
      (fun j => toI (node n j.val)))).hi < 0 ∨
      0 < (legacyFactors (toI (node n i.val)) ((CertConversion.other i).map
      (fun j => toI (node n j.val)))).lo := by
    have e : (other (nodes n) i.val).map toI =
        (CertConversion.other i).map (fun j => toI (node n j.val)) := by rw [old_other_eq,List.map_map]; rfl
    rw [←e,←oldFactors_eq]
    exact hs
  exact legacy_cardinal_mem (CertConversion.other i) (fun j => old_node_mem j) hz (old_node_mem i) hs'

#print axioms fold_toI
#print axioms old_card_pair
#print axioms old_cardinalAt_mem
open Finset
open Joint104.Literal.Width

theorem normalized_cardinal (p : Panel) (z : ℝ) (i : Fin p.n) :
    (((CertConversion.other i).map (fun j => z-normalized j)).prod /
       ((CertConversion.other i).map (fun j => normalized i-normalized j)).prod) =
       p.cardinal (p.lo+(p.hi-p.lo)*z) i := by
  have hn : (CertConversion.other i).Nodup := Finset.sort_nodup _ _
  have hu : (CertConversion.other i).toFinset = univ.erase i := by
    ext j; simp [CertConversion.other]
  rw [← List.prod_toFinset _ hn,← List.prod_toFinset _ hn,hu]
  unfold Panel.cardinal
  rw [← prod_div_distrib,← prod_div_distrib]
  apply prod_congr rfl
  intro j hj
  have e₁ : p.lo+(p.hi-p.lo)*z-p.point j = (p.hi-p.lo)*(z-normalized j) := by
    unfold Panel.point Unified.Local19.node normalized
    ring
  have e₂ : p.point i-p.point j = (p.hi-p.lo)*(normalized i-normalized j) := by
    unfold Panel.point Unified.Local19.node normalized
    ring
  rw [e₁,e₂,mul_div_mul_left _ _ (sub_ne_zero.mpr p.lt.ne')]

/-- Real local x corresponding exactly to old clippedX with its special 1/3 endpoint. -/
def localXReal (r : Joint104.Literal.Local.Input) (z : ℝ) : ℝ :=
  if r.x ≤ 333333 then
    (1000000:ℝ)/3000000 + ((3*r.y:ℕ)-1000000:ℤ)/3000000*z
  else (r.x:ℝ)/1000000+((r.y:ℝ)-r.x)/1000000*z

def localYReal (r : Joint104.Literal.Local.Input) (z : ℝ) : ℝ :=
  (r.lo:ℝ)/1000+((r.hi:ℝ)-r.lo)/1000*z

theorem old_clippedX_mem (r : Joint104.Literal.Local.Input) {u : OldI} {z : ℝ}
    (hz : inside (toI u) z) :
    inside (toI (Joint104.Literal.Upstream.clippedX r u)) (localXReal r z) := by
  unfold Joint104.Literal.Upstream.clippedX localXReal
  split
  next h =>
    have t := old_atNode_mem 1000000 (3*r.y) 3000000 (by decide) hz
    push_cast at t ⊢
    exact t
  next h =>
    exact old_atNode_mem r.x r.y 1000000 (by decide) hz

def oldXNormalized (r : Joint104.Literal.Local.Input) (u : OldI) :=
  Joint104.Literal.Fixed.divide (delta (Joint104.Literal.Upstream.clippedX r u) (ratio 1 3)) (ratio 899 12000)
def oldYNormalized (r : Joint104.Literal.Local.Input) (u : OldI) :=
  Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.point 2) (atNode r.lo r.hi 1000 u)

theorem oldXNormalized_mem (r : Joint104.Literal.Local.Input) {u : OldI} {z : ℝ}
    (hz : inside (toI u) z) :
    inside (toI (oldXNormalized r u)) ((localXReal r z-1/3)/(899/12000)) := by
  have h := old_clippedX_mem r hz
  have h₁ := old_ratio_mem 1 3 (by decide)
  have h₂ := old_ratio_mem 899 12000 (by decide)
  unfold oldXNormalized delta
  rw [divide_eq,add_eq,neg_eq]
  exact divide_mem (sub_mem h h₁) h₂ (by decide +kernel)

theorem oldYNormalized_mem (r : Joint104.Literal.Local.Input) {u : OldI} {z : ℝ}
    (hz : inside (toI u) z) :
    inside (toI (oldYNormalized r u)) (2*localYReal r z) := by
  unfold oldYNormalized localYReal
  rw [mul_eq,point_eq]
  exact mul_mem (point_mem 2) (old_atNode_mem r.lo r.hi 1000 (by decide) hz)

theorem old_x_card (r : Joint104.Literal.Local.Input) {u : OldI} {z : ℝ}
    (hz : inside (toI u) z) (i : Fin 13)
    (ok : ((Joint104.Control.cardinalAt (nodes 13) (oldXNormalized r u))[i.val]?.getD
      (false,Joint104.Literal.Fixed.point 0)).1 = true) :
    inside (toI (((Joint104.Control.cardinalAt (nodes 13) (oldXNormalized r u))[i.val]?.getD
      (false,Joint104.Literal.Fixed.point 0)).2)) (globalX.cardinal (localXReal r z) i) := by
  have h := old_cardinalAt_mem i (oldXNormalized_mem r hz) ok
  let a := (localXReal r z-1/3)/(899/12000)
  have he : (((CertConversion.other i).map (fun j => a-normalized j)).prod /
      ((CertConversion.other i).map (fun j => normalized i-normalized j)).prod) =
      globalX.cardinal (globalX.lo+(globalX.hi-globalX.lo)*a) i :=
    normalized_cardinal globalX a i
  dsimp only [a] at he
  rw [he] at h
  have e : globalX.lo+(globalX.hi-globalX.lo)*((localXReal r z-1/3)/(899/12000)) =
      localXReal r z := by norm_num [globalX]; ring
  rw [e] at h
  exact h

theorem old_y_card (r : Joint104.Literal.Local.Input) {u : OldI} {z : ℝ}
    (hz : inside (toI u) z) (i : Fin 19)
    (ok : ((Joint104.Control.cardinalAt (nodes 19) (oldYNormalized r u))[i.val]?.getD
      (false,Joint104.Literal.Fixed.point 0)).1 = true) :
    inside (toI (((Joint104.Control.cardinalAt (nodes 19) (oldYNormalized r u))[i.val]?.getD
      (false,Joint104.Literal.Fixed.point 0)).2)) (globalBeta.cardinal (localYReal r z) i) := by
  have h := old_cardinalAt_mem i (oldYNormalized_mem r hz) ok
  let a := 2*localYReal r z
  have he : (((CertConversion.other i).map (fun j => a-normalized j)).prod /
      ((CertConversion.other i).map (fun j => normalized i-normalized j)).prod) =
      globalBeta.cardinal (globalBeta.lo+(globalBeta.hi-globalBeta.lo)*a) i :=
    normalized_cardinal globalBeta a i
  dsimp only [a] at he
  rw [he] at h
  have e : globalBeta.lo+(globalBeta.hi-globalBeta.lo)*(2*localYReal r z) =
      localYReal r z := by norm_num [globalBeta]; ring
  rw [e] at h
  exact h

#print axioms normalized_cardinal
#print axioms old_clippedX_mem
#print axioms oldXNormalized_mem
#print axioms oldYNormalized_mem
#print axioms old_x_card
#print axioms old_y_card
end Old104Adapter