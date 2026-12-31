import L18A20Groups

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
open CertTree CertConversion CertLiteral SHEUnified.R1
open MeasureTheory SHEUnified.Group24
open Unified.Theory07 (Density)
open Joint104.Literal.Lanes (Plan Leaf atLayer)
open L29Dual (P Valid)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

namespace Direct

/- Exact scalar transport, restricted to the 22×2×2×15 live coordinates. -/
open Joint104.Literal.Lanes

def Aligned (xs : List ℕ) (T : Tensor) :=
  ∀ k < 22, ∀ i < 2, ∀ j < 2, ∀ c < 15,
    value (atLayer xs k) (15*(2*i+j)+c) = T k i j c

theorem atRoot (l : Leaf) : Aligned l.layers (CertStream.tensor (literalPacket l)) := by
  intro k hk i hi j hj c hc
  simp [CertStream.tensor,literalPacket,hk,hi,hj,hc]

theorem zipAt {x y : ℤ} {xs ys : List ℤ} {k : ℕ}
    (hx : xs[k]? = some x) (hy : ys[k]? = some y) :
    (List.zipWith ceilMean xs ys)[k]? = some (ceilMean x y) := by
  induction k generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all
  | succ k ih =>
    cases xs with
    | nil => simp at hx
    | cons u us =>
      cases ys with
      | nil => simp at hy
      | cons v vs => exact ih (xs := us) (ys := vs) hx hy

theorem splitAt {n s : ℕ} {a : ℕ → ℤ} {xs : List ℤ}
    (vals : ∀ j < n, xs[j]? = some (tri a s j)) (k : ℕ) (hk : k < n) :
    (scalarSplit n xs).1[k]? = some (tri a (s+k) 0) ∧
    (scalarSplit n xs).2[k]? = some (tri a (s+k) (n-1-k)) := by
  induction n generalizing xs s k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [scalarSplit,vals 0 (by omega),vals n (by omega)]
    | succ k =>
      have nx : ∀ j < n, (List.zipWith ceilMean xs xs.tail)[j]? =
          some (tri a (s+1) j) := by
        intro j hj
        have t : xs.tail[j]? = some (tri a s (j+1)) := by
          simpa using vals (j+1) (by omega)
        rw [zipAt (vals j (by omega)) t,tri,ceilMean]
        simp [sub_eq_add_neg, add_comm]
      have r := ih nx k (by omega)
      simpa [scalarSplit,show s+1+k=s+(k+1) by omega,
        show n-1-k = n-(k+1) by omega] using r

theorem splitLen (n : ℕ) (xs : List ℤ) :
    (scalarSplit n xs).2.length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [scalarSplit,ih]

theorem childData {xs : List ℕ} {T : Tensor} {l r : Plan}
    (reg : Regular xs 22) (align : Aligned xs T)
    (dt : Detailed xs (.split l r)) :
    Aligned (divide 22 xs).1 (halfLo T) ∧
    Aligned (divide 22 xs).2.reverse (halfHi T) := by
  have both (k : ℕ) (hk : k < 22) (i : ℕ) (hi : i < 2)
      (j : ℕ) (hj : j < 2) (c : ℕ) (hc : c < 15) :
      let a := fun t => T t i j c
      let idx := 15*(2*i+j)+c
      value (atLayer (divide 22 xs).1 k) idx = lower a k ∧
      value (atLayer (divide 22 xs).2.reverse k) idx = upper 21 a k := by
    let a := fun t => T t i j c
    let idx := 15*(2*i+j)+c
    have hidx : idx < 60 := by unfold idx; omega
    have vals : ∀ t < 22, (line idx xs)[t]? = some (tri a 0 t) := by
      intro t ht
      have loc := List.getElem?_eq_getElem (show t < xs.length by rw [reg.1]; exact ht)
      have h := align t ht i hi j hj c hc
      rw [atLayer,loc] at h
      rw [line,List.getElem?_map,loc]
      exact congrArg some h
    obtain ⟨lo,hi'⟩ := dt.1 idx hidx
    have left := (splitAt vals k hk).1
    have right := (splitAt vals (21-k) (by omega)).2
    let ys := (scalarSplit 22 (line idx xs)).2
    have len : ys.length = 22 := splitLen _ _
    have rv : ys.reverse[k]? = some (upper 21 a k) := by
      rw [List.getElem?_reverse (by omega),len]
      simpa [ys,upper,show 22-1-(21-k)=k by omega] using right
    have r0 : (line idx (divide 22 xs).2.reverse)[k]? = some (upper 21 a k) := by
      rw [hi']; exact rv
    have l0 : (line idx (divide 22 xs).1)[k]? = some (lower a k) := by
      rw [lo]; simpa [lower] using left
    have lift {ts : List ℕ} {u : ℤ} (h : (line idx ts)[k]? = some u) :
        value (atLayer ts k) idx = u := by
      rw [line,List.getElem?_map] at h
      cases get : ts[k]? with
      | none => simp [get] at h
      | some z => simpa [atLayer,get] using (show value z idx = u by simpa [get] using h)
    exact ⟨lift l0,lift r0⟩
  exact ⟨fun k hk i hi j hj c hc => (both k hk i hi j hj c hc).1,
    fun k hk i hi j hj c hc => (both k hk i hi j hj c hc).2⟩

theorem peakEq {x y : ℕ → ℤ} {m : ℕ}
    (e : ∀ j ≤ m, x j = y j) : Literal.peak x m = Legacy.peak y m := by
  induction m with
  | zero => exact e 0 le_rfl
  | succ m ih =>
    rw [Literal.peak, Legacy.peak,ih (fun j hj => e j (by omega)), e _ le_rfl]

theorem chordEq {x y : ℕ → ℤ} (e : ∀ j ≤ 21, x j = y j) (k : ℕ) (hk : k ≤ 21) :
    Literal.chord 21 x k = Legacy.chord 21 y k := by
  unfold Literal.chord Legacy.chord Literal.liftBy Legacy.liftBy
  rw [e k hk]
  have eq := peakEq (x := fun i => ((21:ℕ):ℤ)*x i - (((21:ℕ):ℤ)-i)*x 0 - (i:ℤ)*x 21)
    (y := fun i => ((21:ℕ):ℤ)*y i - (((21:ℕ):ℤ)-i)*y 0 - (i:ℤ)*y 21)
    (m := 21) (by intro i hi; rw [e i hi,e 0 (by decide),e 21 le_rfl])
  rw [eq]

theorem chordCost {xs ws : List ℕ} {T : Tensor} (h : Detailed xs (.chord ws))
    (a : Aligned xs T) (k : ℕ) (hk : k ≤ 1) (i : ℕ) (hi : i ≤ 1)
    (j : ℕ) (hj : j ≤ 1) :
    sameCost (atLayer ws (4*k+2*i+j)) (lifted T k i j) := by
  intro c hc
  let x := fun t => value (atLayer xs t) (15*(2*i+j)+c)
  have eq : ∀ t ≤ 21, x t = T t i j c :=
    fun t ht => a t (by omega) i (by omega) j (by omega) c hc
  have d := h.2 (2*i+j) (by omega) c hc
  interval_cases k
  · simpa [Literal.component, CertAmp.lifted] using d.1.trans (chordEq eq 0 (by decide))
  · rw [show 4*1+2*i+j = 4+(2*i+j) by omega]
    exact d.2.trans (chordEq eq 21 le_rfl)

theorem maximumCost {xs ws : List ℕ} {T : Tensor}
    (reg : Regular xs 22) (h : Detailed xs (.maximum ws)) (a : Aligned xs T) :
    sameCost (atLayer ws 0) (greatest T) := by
  intro c hc
  obtain ⟨bound,z,hz,m,hm,eq⟩ := h.2 c hc
  apply le_antisymm
  · obtain ⟨k,hk⟩ := List.getElem?_of_mem hz
    have lt := (List.getElem?_eq_some_iff.mp hk).choose
    rw [reg.1] at lt
    let p : Idx := (⟨k,lt⟩,⟨m/2,by omega⟩,⟨m%2,by omega⟩)
    have top := Finset.le_sup' (fun u : Idx => T u.1 u.2.1 u.2.2 c)
      (Finset.mem_univ p)
    have rel := a k lt (m/2) (by omega) (m%2) (by omega) c hc
    rw [show 2*(m/2)+m%2=m by omega,atLayer,hk,Option.getD_some] at rel
    exact eq.symm.le.trans (rel.le.trans top)
  · apply Finset.sup'_le
    intro u _
    have lt : u.1.val < xs.length := by rw [reg.1]; exact u.1.isLt
    have mem : atLayer xs u.1.val ∈ xs := by
      rw [atLayer,List.getElem?_eq_getElem lt,Option.getD_some]
      exact List.getElem_mem _
    rw [← a _ u.1.isLt _ u.2.1.isLt _ u.2.2.isLt _ hc]
    exact bound _ mem _ (by omega)

#print axioms atRoot
#print axioms zipAt
#print axioms splitAt
#print axioms splitLen
#print axioms childData
#print axioms peakEq
#print axioms chordEq
#print axioms chordCost
#print axioms maximumCost
end Direct
end L18Link19
end
