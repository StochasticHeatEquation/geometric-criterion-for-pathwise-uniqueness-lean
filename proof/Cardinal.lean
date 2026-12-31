import Ops
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Finset
noncomputable section
namespace CertOps
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def accumulate {ι : Type} (f : ι → Interval) : Interval → List ι → Interval
  | a, [] => a
  | a, i::is => accumulate f (mul a (f i)) is

theorem product_mem {ι : Type} {f : ι → Interval} {g : ι → ℝ}
    (hf : ∀ i, inside (f i) (g i)) (is : List ι) {a : Interval} {x : ℝ}
    (ha : inside a x) : inside (accumulate f a is) (x*(is.map g).prod) := by
  induction is generalizing x a with
  | nil => simpa [accumulate] using ha
  | cons i is ih =>
    rw [accumulate,List.map_cons,List.prod_cons,← mul_assoc]
    exact ih (mul_mem ha (hf i))

def orderedProduct {ι : Type} [LinearOrder ι] (t : Finset ι)
    {g : ι → ℝ} (f : ∀ i, Encl (g i)) : Encl (∏ i ∈ t, g i) := by
  let l := t.sort (· ≤ ·)
  have h := product_mem (f := fun i => (f i).val) (g := g) (fun i => (f i).mem) l one_mem
  rw [one_mul,← List.prod_toFinset g (show l.Nodup from Finset.sort_nodup _ _)] at h
  have hl : l.toFinset = t := by ext i; simp [l]
  rw [hl] at h
  exact ⟨_,h⟩

def factors (X : Panel) {s : ℝ} (a : Encl s) (p : ∀ i, Encl (X.point i)) (j : Fin X.n) :
    Encl (∏ i ∈ univ.erase j, (s-X.point i)) :=
  orderedProduct _ (g := fun i => s-X.point i) (fun i => ⟨_,sub_mem a.mem (p i).mem⟩)

def reciprocal {x : ℝ} (a : Encl x) (h : 0 < a.val.lo ∨ a.val.hi < 0) : Encl x⁻¹ := by
  by_cases hp : 0 < a.val.lo
  · exact ⟨_,inv_mem a.mem hp⟩
  · exact ⟨_,CertOrdinary.negative_inv a.mem (h.resolve_left hp)⟩

def cardinal (X : Panel) {s : ℝ} (a : Encl s) (p : ∀ i, Encl (X.point i)) (j : Fin X.n)
    (h : 0 < (factors X (p j) p j).val.lo ∨ (factors X (p j) p j).val.hi < 0) :
    Encl (X.cardinal s j) := by
  unfold Panel.cardinal
  rw [div_eq_mul_inv]
  exact ⟨_,mul_mem (factors X a p j).mem (reciprocal (factors X (p j) p j) h).mem⟩

theorem bracket {l r : ℝ} (hl : -1 < l) (hr : r < 1) (hlt : l ≤ r)
    (hs : (rodrigues 19).eval l * (rodrigues 19).eval r < 0) :
    ∃ t ∈ Set.Icc l r, (rodrigues 19).eval t = 0 ∧ t ∈ Set.Ioo (-1:ℝ) 1 := by
  have h : ContinuousOn (fun x => (rodrigues 19).eval x) (Set.Icc l r) :=
    (rodrigues 19).continuous.continuousOn
  have he : (0:ℝ) ∈ (fun x => (rodrigues 19).eval x) '' Set.Icc l r := by
    rcases mul_neg_iff.mp hs with hh | hh
    · exact intermediate_value_Icc' hlt h ⟨hh.2.le,hh.1.le⟩
    · exact intermediate_value_Icc hlt h ⟨hh.1.le,hh.2.le⟩
  obtain ⟨t,ht,het⟩ := he
  exact ⟨t,ht,het,hl.trans_le ht.1,ht.2.trans_lt hr⟩

#print axioms product_mem
#print axioms orderedProduct
#print axioms reciprocal
#print axioms cardinal
#print axioms bracket
end CertOps

