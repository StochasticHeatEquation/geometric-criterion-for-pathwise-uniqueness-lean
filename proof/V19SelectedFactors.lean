import V19ThinTableB
import V19Selection
noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Unified.Local19 SHEUnified.R1
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512


def project (u : Fixed.I) : Grid := ⟨u.lo,u.hi⟩

def lag (l : ℕ) := earlyMatrix[l]?.getD []
def picked (xs : List (ℕ × ℕ)) (p : ℕ) := xs[p]?.getD (0,0)

def original : V19Table.Factors where
  C l p := project (leftEntry (picked (lag l) p))
  W p j := project (rightEntry j (picked reductionData p))
  U p j := project (Product.wInterval (32+p) j)
  H i v k l := project (Product.hInterval i v k l)
  lagWidth := lagWidth
  lagMag := lagMag
  redWidth := redWidth
  redMag := redMag

theorem lag_data (h : Selection) {l : ℕ} (hl : l < 32) :
    Left (lag l) lagWidth lagMag ∧ LagComputed l (lag l) := by
  have e := h.parameters l (by omega) 0 (by decide)
  rw [RightOrigin,ite_eq_left hl] at e
  obtain ⟨xs,hx,ok,left,_⟩ := e
  rw [lag,hx]
  exact ⟨left,ok⟩

theorem reduction_data (h : Selection) : Right reductionData redWidth redMag := by
  have e := h.parameters 0 (by decide) 0 (by decide)
  rw [RightOrigin,ite_eq_left (by decide : 0 < 32)] at e
  obtain ⟨_,_,_,_,right,_⟩ := e
  exact right

theorem pre_data (h : Selection) {p j : ℕ} (hp : p < 1710) (hj : j < 247) :
    PreWeight p j := by
  have e := h.parameters 0 (by decide) j hj
  rw [RightOrigin,ite_eq_left (by decide : 0 < 32)] at e
  obtain ⟨_,_,_,_,_,all,_⟩ := e
  exact all p hp

theorem picked_mem {xs : List (ℕ × ℕ)} {p : ℕ} (len : xs.length = 1710) (hp : p < 1710) :
    picked xs p ∈ xs := by
  have e : p < xs.length := by omega
  rw [picked,List.getElem?_eq_getElem e]
  exact List.getElem_mem e

theorem C_bound (h : Selection) (l : ℕ) (hl : l < 32) (p : ℕ) (hp : p < 1710) :
    V19Table.permitted (original.C l p) original.lagWidth original.lagMag := by
  have e := (lag_data h hl).1
  exact e.2.2 _ (picked_mem e.1 hp)

theorem W_bound (h : Selection) (p : ℕ) (hp : p < 1710) (j : ℕ) (hj : j < 247) :
    V19Table.permitted (original.W p j) original.redWidth original.redMag := by
  have e := reduction_data h
  exact (e.2 _ (picked_mem e.1 hp)).2 j hj

theorem zip_eq (h : Selection) {l : ℕ} (hl : l < 32) (j : ℕ) :
    earlyCenter reductionData (lag l) j = original.earlyCenter l j := by
  have hl' := (lag_data h hl).1.1
  have hr := (reduction_data h).1
  have e := V19Table.zip_center (lag l) reductionData
    (fun x => project (leftEntry x)) (fun x => project (rightEntry j x))
    (original.C l) (fun p => original.W p j) hl' hr
    (fun p hp => ⟨picked (lag l) p,by
      rw [picked,List.getElem?_eq_getElem (by omega : p < (lag l).length)];rfl,rfl⟩)
    (fun p hp => ⟨picked reductionData p,by
      rw [picked,List.getElem?_eq_getElem (by omega : p < reductionData.length)];rfl,rfl⟩)
  unfold earlyCenter earlyInputs
  rw [List.map_map]
  rw [List.map_map] at e
  exact e

theorem W_exact (h : Selection) {l : ℕ} (_hl : l < 507) (j : ℕ) :
    original.wInterval l j = project (Product.wInterval l j) := by
  rw [V19Table.Factors.wInterval]
  by_cases ht : l < 32
  · rw [ite_eq_left ht,← zip_eq h ht,Product.wInterval,ite_eq_left ht]
    rfl
  · rw [ite_eq_right ht]
    change project (Product.wInterval (32+(l-32)) j) = _
    rw [Nat.add_sub_of_le (le_of_not_gt ht)]

#print axioms lag_data
#print axioms reduction_data
#print axioms C_bound
#print axioms W_bound
#print axioms W_exact
end V19Receipt
