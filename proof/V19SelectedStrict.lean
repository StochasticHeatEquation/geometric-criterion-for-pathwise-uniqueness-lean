import V19SelectedFactors
noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Unified.Local19 SHEUnified.R1
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512


theorem peak_congr {n : ℕ} {f g : ℕ → ℕ} (e : ∀ j < n, f j = g j) :
    V19Table.peak n f = Product.peak n g := by
  unfold V19Table.peak Product.peak
  rw [List.map_congr_left (f:=f) (g:=g) (fun i hi => e i (List.mem_range.mp hi))]

theorem wm_exact (h : Selection) {f : Grid → ℕ} {g : Fixed.I → ℕ}
    (eq : ∀ u, f (project u) = g u) :
    original.wMax f = Product.wMax g := by
  unfold V19Table.Factors.wMax Product.wMax
  apply peak_congr
  intro l hl
  apply peak_congr
  intro j _
  rw [W_exact h hl,eq]

theorem exact_error (h : Selection) (i : ℕ) :
    original.exactError i = Product.exactError i := by
  have e₁ : original.wMax V19Table.spread = Product.wMax Product.spread :=
    wm_exact h (fun _ => rfl)
  have e₂ : original.wMax V19Table.magnitude = Product.wMax Product.magnitude :=
    wm_exact h (fun _ => rfl)
  unfold V19Table.Factors.exactError
  rw [e₁,e₂]
  rfl

theorem center_terms (h : Selection) (i v k j : ℕ) :
    original.centerTerms i v k j = Product.centerTerms i v k j := by
  unfold V19Table.Factors.centerTerms Product.centerTerms
  apply List.map_congr_left
  intro l hl
  rw [W_exact h (List.mem_range.mp hl)]
  rfl

/-- No rounding or normalization is substituted for the old center and
    signed offset test. This is its direct projection from Selection. -/
theorem strict (h : Selection) : original.Strict table := by
  intro i v x b k
  obtain ⟨g,ys,hg,valid,tag,hy,small,e,cmp⟩ := h.strictTable i v x b k
  dsimp only
  rw [center_terms h, exact_error h]
  unfold table
  rw [hy,Option.getD_some]
  exact cmp

theorem small_table (h : Selection) (i : Fin 55) (v : Fin 22)
    (x : Fin 13) (b : Fin 19) (k : Fin 20) :
    (table i v x b k).natAbs < 2^52 := by
  obtain ⟨_,_,_,_,_,hy,t⟩ := h.strictTable i v x b k
  unfold table
  rw [hy,Option.getD_some]
  exact t.1

theorem cell {start q : ℕ} {raw : List (List ℕ)} {ys : List ℕ}
    {i : Fin 55} (e : start+q = i.val) (v : Fin 22) (x : Fin 13)
    (b : Fin 19) (k : Fin 20)
    (h : ControlPack.Cell start q v x b k raw ys) :
    ∃ row word, raw[k.val]? = some row ∧ row[x.val*19+b.val]? = some word ∧
      ControlPack.decode word (22*q+v.val) = table i v x b k * 2^174 := by
  obtain ⟨r,w,hr,hw,hy,eq⟩ := h
  rw [e] at hy
  refine ⟨r,w,hr,hw,?_⟩
  unfold table
  rw [hy,Option.getD_some]
  exact eq

#print axioms exact_error
#print axioms center_terms
#print axioms strict
#print axioms cell
end V19Receipt
