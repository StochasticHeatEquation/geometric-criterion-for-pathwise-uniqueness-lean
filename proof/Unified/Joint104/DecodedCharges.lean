import Unified.Joint104.PanelProof

namespace Joint104.Literal.ControlPack
open Control
set_option maxHeartbeats 4000000

theorem foldBound {xs : List Nat} {m a : Nat} :
    xs.foldl max a ≤ m ↔ a ≤ m ∧ ∀ x ∈ xs, x ≤ m := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,Nat.max_le,List.forall_mem_cons,and_assoc]

theorem wordBound {v m} : maxWord v ≤ m ↔ ∀ n < 110, (decode v n).natAbs ≤ m := by
  have t (xs : List Nat) (a : Nat) :
      xs.foldl (fun z i => max z (wordAbs v i)) a = (xs.map (wordAbs v)).foldl max a := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => exact ih _
  rw [maxWord,t]
  simp only [foldBound,Nat.zero_le,true_and,List.forall_mem_map,List.mem_range,wordAbs_eq]

theorem peakBound {xs m} : peak xs ≤ m ↔
    ∀ n < 110, ∀ z ∈ readRow n xs, z.natAbs ≤ m := by
  simp only [peak,foldBound,Nat.zero_le,true_and,List.forall_mem_map,wordBound,readRow]
  exact ⟨fun h n hn v hv => h v hv n hn,fun h v hv n hn => h n hn v hv⟩

theorem maxBound {xs m} : maximum xs ≤ m ↔
    ∀ ys ∈ xs, ∀ n < 110, ∀ z ∈ readRow n ys, z.natAbs ≤ m := by
  simp only [maximum,foldBound,Nat.zero_le,true_and,List.forall_mem_map,peakBound]

def fieldAt (d : Control.Data) (p i h c : Nat) :=
  let s := localSite d c
  calculate (fieldRow s p i h (unshifted (p+i) h d.p)) s.coefficients

def inputFor (d : Control.Data) (n p i h j : Nat) :=
  (List.range n).map (fun c => ((fieldAt d p i h c)[j]?).getD 0)

theorem fieldAt_eq {p d raw basis n} (a : Products p d raw basis n)
    {i h} (hi : i < 5) (hh : h < 22) :
    (stacked d raw basis n).map (readRow (22*i+h)) =
      (List.range n).map (fieldAt d p i h) := by
  rw [stacked,List.map_map]
  apply List.map_congr_left
  intro c hc
  exact (exactSite a.table a.amplitudes a.heights (a.sites c (List.mem_range.mp hc))).2.2 i hi h hh

theorem parameterRead {p d raw basis n i rows}
    (a : Products p d raw basis n) (same : sameGrid d raw basis n i rows = true)
    (hi : i < 5) {u : Nat} {v} (loc : rows[u]? = some v) :
    ∃ w, d.param.low[u]? = some w ∧ ∀ j < 15, ∀ h < 22,
      packedEntry v j h = Width.quantized (inputFor d n p i h j) w := by
  obtain ⟨w,hw,e⟩ := parameterAt a same hi loc
  refine ⟨w,hw,?_⟩
  intro j hj h hh
  rw [e j hj h hh,localEntry]
  have t := congrArg (List.map (fun ys : List Int => (ys[j]?).getD 0)) (fieldAt_eq a hi hh)
  simp only [List.map_map,Function.comp_def] at t
  rw [t]
  rfl

theorem fieldBound {p d raw basis n m} (a : Products p d raw basis n) :
    maximum (stacked d raw basis n) ≤ m ↔
    ∀ c < n, ∀ i < 5, ∀ h < 22, ∀ z ∈ fieldAt d p i h c, z.natAbs ≤ m := by
  rw [maxBound,stacked]
  simp only [List.forall_mem_map,List.mem_range]
  constructor
  · intro t c hc i hi h hh
    have e := (exactSite a.table a.amplitudes a.heights (a.sites c hc)).2.2 i hi h hh
    rw [fieldAt,←e]
    exact t c hc _ (by omega)
  · intro t c hc q hq
    have e := (exactSite a.table a.amplitudes a.heights (a.sites c hc)).2.2
      (q/22) (by omega) (q%22) (by omega)
    rw [show q = 22*(q/22)+q%22 by omega,e]
    exact t c hc _ (by omega) _ (by omega)

#print axioms maxBound
#print axioms parameterRead
#print axioms fieldBound
end Joint104.Literal.ControlPack
