import Unified.Theory05.Original
import Unified.Theory05.Power
import Unified.Theory05.Keys

noncomputable section
namespace Theory05

def greatest (xs : List ℕ) := xs.foldl max 0

private theorem fold_bound {x : ℕ} (xs : List ℕ) (a : ℕ) (h : x ≤ a ∨ x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simpa using h
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases h with h|h
    · exact ih _ (.inl (h.trans (le_max_left ..)))
    rcases List.mem_cons.mp h with rfl | h
    · exact ih _ (.inl (le_max_right ..))
    · exact ih _ (.inr h)

theorem greatest_bound {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ greatest xs :=
  fold_bound xs 0 (.inr h)

def shifts (m : ℕ) : List ℤ := (List.range (2*m+1)).map fun (i : ℕ) => (i:ℤ)-m

def reflected (ts : List ℕ) := greatest (List.zipWith (· + ·) ts ts.reverse)

theorem reflected_bound {m : ℕ} {s : ℤ} (hs : -(m:ℤ) ≤ s ∧ s ≤ m) (T : ℤ → ℕ) :
    T s + T (-s) ≤ reflected ((shifts m).map T) := by
  let i := (s+m).toNat
  let xs := (shifts m).map T
  have hi : i < 2*m+1 := by unfold i; omega
  have len : xs.length = 2*m+1 := by simp [xs, shifts]
  have h : i < (List.zipWith (· + ·) xs xs.reverse).length := by simp [len,hi]
  have eq : (List.zipWith (· + ·) xs xs.reverse)[i] = T s + T (-s) := by
    rw [List.getElem_zipWith,List.getElem_reverse]
    simp only [xs,shifts,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
    rw [show (i:ℤ)-m = s by unfold i; omega,
        show (((2*m+1-1-i : ℕ) : ℤ)-m) = -s by unfold i; omega]
  apply greatest_bound
  rw [← eq]
  exact List.getElem_mem h

def trap (ws : List ℕ) := 2*ws.sum - ws.headD 0 - ws.getLastD 0
def sweep (a : ℝ) : List ℝ → ℝ
  | [] => 0
  | b::bs => a + b + sweep b bs

def adjacent : List ℝ → ℝ
  | [] => 0
  | a::xs => sweep a xs

private theorem sweep_bound {α : Type} (g : α → ℝ) (w : α → ℕ)
    (a : α) (xs : List α) (h : ∀ z ∈ a::xs, g z ≤ (w z : ℝ) / 2^45) :
    sweep (g a) (xs.map g) * 2^45 + ((xs.map w).getLastD (w a) : ℝ) ≤
      (w a : ℝ) + 2*((xs.map w).sum : ℝ) := by
  induction xs generalizing a with
  | nil => simp [sweep]
  | cons b bs ih =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hi := ih b (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,List.map_cons,sweep,List.getLastD_cons,List.sum_cons]
    rw [Nat.cast_add]
    linarith

theorem trap_bound {α : Type} (g : α → ℝ) (w : α → ℕ)
    (xs : List α) (h : ∀ z ∈ xs, g z ≤ (w z : ℝ) / 2^45) :
    adjacent (xs.map g) ≤ (trap (xs.map w) : ℝ) / 2^45 := by
  cases xs with
  | nil => simp [adjacent,trap]
  | cons a xs =>
    have hi := sweep_bound g w a xs h
    rw [List.map_cons,List.map_cons,adjacent,trap,List.sum_cons,List.headD_cons,List.getLastD_cons]
    rw [le_div_iff₀ (by positivity)]
    let l := (xs.map w).getLastD (w a)
    have ht : (w a:ℝ) + 2*((xs.map w).sum : ℝ) ≤
        ((2*(w a+(xs.map w).sum)-w a-l:ℕ):ℝ) + (l:ℝ) := by
      exact_mod_cast (show w a + 2*(xs.map w).sum ≤
        2*(w a+(xs.map w).sum)-w a-l+l by omega)
    unfold l at ht
    linarith

def peak (d m : ℕ) (ps : List Node) :=
  greatest ((shifts m).map fun s => greatest (ps.map (value d s)))

theorem peak_bound {d m : ℕ} {ps : List Node} {q : Node} (hq : q ∈ ps)
    {s : ℤ} (hs : -(m:ℤ) ≤ s ∧ s ≤ m) :
    value d s q ≤ peak d m ps := by
  have hs' : s ∈ shifts m := by
    exact List.mem_map.mpr ⟨(s+m).toNat,List.mem_range.mpr (by omega),by omega⟩
  exact (greatest_bound (List.mem_map_of_mem (f := value d s) hq)).trans
    (greatest_bound (List.mem_map_of_mem (f := fun t => greatest (ps.map (value d t))) hs'))

#print axioms reflected_bound
#print axioms trap_bound
#print axioms peak_bound
end Theory05
