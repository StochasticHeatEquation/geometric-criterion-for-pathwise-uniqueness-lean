import V19OpsFast

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 2600
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

theorem point_at {n : ℕ} (i : Fin n) (a b k : ℕ) (h : 0 < k) :
    inside (toGrid (Width.atNode a b k (Cardinal.node n i)))
      (Unified.Local19.node ((a:ℝ)/k) ((b:ℝ)/k) n i) := by
  have hd : (0:ℤ) < k := by exact_mod_cast h
  have t := add_mem (divInt_mem (point_mem a) hd)
    (mul_mem (divInt_mem (point_mem ((b:ℤ)-a)) hd) (old_node_mem i))
  push_cast at t
  unfold Unified.Local19.node
  convert t using 1
  · rfl
  · ring

def sourceConst (x b : ℕ) : I × I × I :=
  let a := Width.atNode 4000 4899 12000 (Cardinal.node 13 x)
  let u := Width.atNode 0 1 2 (Cardinal.node 19 b)
  let d := Fixed.mul (Width.delta (Fixed.point 2) u) a
  (d,Fixed.divide (Fixed.point (-1)) d, Width.delta (Fixed.add d u) Fixed.one)


theorem pairs_at {α β γ : Type} (f : ℕ → α) (g : ℕ → β) (F : α → β → γ)
    {a b : ℕ} (i : Fin a) (j : Fin b) :
    (((List.range a).map f).flatMap (fun z => ((List.range b).map g).map (F z)))[i.val*b+j.val]? =
      some (F (f i) (g j)) := by
  rw [List.flatMap_map]
  simp only [Function.comp_def,List.map_map]
  let r : ℕ → List γ := fun k => (List.range b).map (fun v => F (f k) (g v))
  have h := tile_at r (k:=b) (fun k => by simp [r]) i.isLt j.isLt
  simpa only [r,List.getElem?_map,List.getElem?_range,j.isLt,if_true,Option.map_some] using h

def mkConst (t v : I) :=
  let x := Width.atNode 4000 4899 12000 t
  let b := Width.atNode 0 1 2 v
  let d := Fixed.mul (Width.delta (Fixed.point 2) b) x
  (d,Fixed.divide (Fixed.point (-1)) d,Width.delta (Fixed.add d b) Fixed.one)

theorem constants_at (x : Fin 13) (b : Fin 19) :
    constants[x.val*19+b.val]? = some (sourceConst x b) :=
  pairs_at (Cardinal.node 13) (Cardinal.node 19) mkConst x b

theorem combine_constants {a v : I} {x b : ℝ}
    (hx : Holds a x) (hb : Holds v b)
    (hp : 0 < (Fixed.mul (Width.delta (Fixed.point 2) v) a).lo) :
    let d := Fixed.mul (Width.delta (Fixed.point 2) v) a
    Holds (Fixed.divide (Fixed.point (-1)) d) (-1/((2-b)*x)) ∧
    Holds (Width.delta (Fixed.add d v) Fixed.one) ((2-b)*x+b-1) := by
  have d := (Holds.two.sub hb).mul hx
  exact ⟨Holds.minus.quo d hp,(d.add hb).sub Holds.one⟩

theorem constants_sound (x : Fin 13) (b : Fin 19) {c : I × I × I}
    (h : constants[x.val*19+b.val]? = some c) (hp : 0 < c.1.lo) :
    let z := (2-globalBeta.point b)*globalX.point x
    Holds c.2.1 (-1/z) ∧ Holds c.2.2 (z+globalBeta.point b-1) := by
  rw [constants_at] at h
  have eq := Option.some.inj h
  subst c
  have hx : Holds (Width.atNode 4000 4899 12000 (Cardinal.node 13 x))
      (globalX.point x) := by
    have hx := point_at x 4000 4899 12000 (by decide)
    change inside _ (Unified.Local19.node (1/3) (1633/4000) 13 x)
    norm_num at hx ⊢
    exact hx
  have hb : Holds (Width.atNode 0 1 2 (Cardinal.node 19 b))
      (globalBeta.point b) := by
    simpa [Panel.point,globalBeta] using point_at b 0 1 2 (by decide)
  exact combine_constants hx hb hp

#print axioms constants_sound
end V19Receipt
