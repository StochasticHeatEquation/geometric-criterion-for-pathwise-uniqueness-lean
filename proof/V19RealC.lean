import V19SelectedInputs
import Old104ConcreteOperand

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Cardinal (nodes atI other)
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

theorem as_grid {a : I} {x : ℝ} (h : inside (Old104Adapter.toI a) x) :
    (project a).contains x := by
  rw [Unified.Local19.Grid.contains,mul_comm]
  exact ⟨(div_le_iff₀ (by positivity : (0:ℝ)<2^224)).mp h.1,
    (le_div_iff₀ (by positivity : (0:ℝ)<2^224)).mp h.2⟩

theorem lag_eq (x : I) (ys : List I) :
    Old104Adapter.toI (lagMul x ys Fixed.one) = legacyFactors (Old104Adapter.toI x) (ys.map Old104Adapter.toI) := by
  have step (zs : List I) (a : I) :
      Old104Adapter.toI (lagMul x zs a) = (zs.map Old104Adapter.toI).foldl
        (fun z y => Unified.Theory07.Grid.Fixed.mul z (legacyDelta (Old104Adapter.toI x) y)) (Old104Adapter.toI a) := by
    induction zs generalizing a with
    | nil => rfl
    | cons y zs ih =>
      change Old104Adapter.toI (lagMul x zs (Fixed.mul a (Width.delta x y))) = _
      rw [ih]
      rfl
  exact step ys _

theorem other_prod {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    ((CertConversion.other i).map f).prod = ∏ j ∈ Finset.univ.erase i, f j := by
  have hn : (CertConversion.other i).Nodup := Finset.sort_nodup _ _
  rw [← List.prod_toFinset f hn]
  have e : (CertConversion.other i).toFinset = Finset.univ.erase i := by
    ext j
    simp [CertConversion.other]
  rw [e]

theorem old_lagrange {n : ℕ} (l : Fin n) {x : ℝ} {m : I}
    (h : inside (Old104Adapter.toI m) x)
    (safe : (lagDen (nodes n) l).hi < 0 ∨ 0 < (lagDen (nodes n) l).lo) :
    inside (Old104Adapter.toI (scalarCardinal (nodes n) l m))
      ((∏ j ∈ Finset.univ.erase l, (x - Unified.Local19.node 0 1 n j)) /
       ∏ j ∈ Finset.univ.erase l,
         (Unified.Local19.node 0 1 n l - Unified.Local19.node 0 1 n j)) := by
  let f : Fin n → I := fun j => Cardinal.node n j
  let g : Fin n → ℝ := Unified.Local19.node 0 1 n
  have hp (i : Fin n) : inside (Old104Adapter.toI (f i)) (g i) := by
    simpa only [g,f,Unified.Local19.node,sub_zero,one_mul,zero_add] using old_node_mem i
  have d : Old104Adapter.toI (lagDen (nodes n) l) =
      legacyFactors (Old104Adapter.toI (f l)) ((CertConversion.other l).map (Old104Adapter.toI ∘ f)) := by
    rw [lagDen,lag_eq,old_at_node,old_other_eq,List.map_map]
  have hs : (Old104Adapter.toI (lagDen (nodes n) l)).hi < 0 ∨ 0 < (Old104Adapter.toI (lagDen (nodes n) l)).lo := safe
  rw [d] at hs
  have result := legacy_cardinal_mem (CertConversion.other l)
    (f := Old104Adapter.toI ∘ f) (g := g) hp h (hp l) hs
  rw [other_prod,other_prod] at result
  rw [scalarCardinal,mul_eq,old_recip_eq,d,lag_eq,old_other_eq,List.map_map]
  exact result

theorem real_C (l : Fin 32) {x : ℝ} {m : I}
    (h : inside (Old104Adapter.toI m) x)
    (safe : (lagDen (nodes 32) l).hi < 0 ∨ 0 < (lagDen (nodes 32) l).lo) :
    (project (scalarCardinal (nodes 32) l m)).contains (shiftedPanel.cardinal x l) :=
  as_grid (old_lagrange l h safe)

#check real_C
#print axioms old_lagrange
#print axioms real_C
end V19Receipt
