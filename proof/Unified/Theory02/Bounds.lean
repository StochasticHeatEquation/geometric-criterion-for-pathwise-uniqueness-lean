import Unified.Theory02.Actual

noncomputable section
open MeasureTheory
namespace Unified.Theory02

/-- For a convex quadratic the endpoint comparison also handles a singleton interval. -/
theorem endpoint {A B C x u v z : ℝ} (hA : 0 ≤ A) (hu : u ≤ x) (hv : x ≤ v)
    (h₁ : A*u^2+B*u+C ≤ z) (h₂ : A*v^2+B*v+C ≤ z) :
    A*x^2+B*x+C ≤ z := by
  rcases le_total (A*(x+u)+B) 0 with h | h
  · nlinarith only [h₁, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h]
  · have hp : 0 ≤ A*(v+x)+B := by
      nlinarith only [h, mul_nonneg hA (sub_nonneg.mpr (hu.trans hv))]
    nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr hv) hp]

/-- Four upper comparisons suffice even if either parameter changes sign. -/
theorem corners {M : Gram} (psd : ∀ a b, 0 ≤ M.q a b)
    {a b u v s t z : ℝ} (ha : u ≤ a) (ha' : a ≤ v) (hb : s ≤ b) (hb' : b ≤ t)
    (us : M.q u s ≤ z) (ut : M.q u t ≤ z) (vs : M.q v s ≤ z) (vt : M.q v t ≤ z) :
    M.q a b ≤ z := by
  have hx : 0 ≤ M.xx := by simpa [Gram.q] using psd 1 0
  have hy : 0 ≤ M.yy := by simpa [Gram.q] using psd 0 1
  have along (x : ℝ) (hs : M.q x s ≤ z) (ht : M.q x t ≤ z) : M.q x b ≤ z := by
    unfold Gram.q at hs ht ⊢
    apply le_trans (le_of_eq (by ring :
      M.xx*x^2 + 2*M.xy*x*b + M.yy*b^2 = M.yy*b^2 + (2*M.xy*x)*b + M.xx*x^2))
    apply endpoint hy hb hb' <;> linarith
  have h₁ := along u us ut
  have h₂ := along v vs vt
  have h := endpoint (B := 2*M.xy*b) (C := M.yy*b^2) (z := z) hx ha ha'
    (by unfold Gram.q at h₁; linarith) (by unfold Gram.q at h₂; linarith)
  unfold Gram.q
  linarith

/-- Lower endpoints for the two linear coefficients and an upper bound for the
quadratic term. The constant column carries the opposite sign. -/
def lowerRow (k : Fin 19) (u s z : ℝ) : Row :=
  fun i => col 9 (2*u) i + col 11 (2*s) i - col 0 z i - col k 1 i

theorem lower_le {a b u s z : ℝ} {M : Gram} (k : Fin 19)
    (ha : u ≤ a) (hb : s ≤ b) (hq : M.q a b ≤ z) (i : Fin 19) :
    lowerRow k u s z i ≤ gramRow k M a b i := by
  have mono (j : Fin 19) {x y : ℝ} (h : x ≤ y) : col j x i ≤ col j y i := by
    unfold col
    split <;> simp [h]
  exact sub_le_sub (sub_le_sub (add_le_add
    (mono 9 (by linarith : 2*u ≤ 2*a)) (mono 11 (by linarith : 2*s ≤ 2*b))) (mono 0 hq))
    le_rfl

theorem boxTransfer {M : Gram} {k : Fin 19} {Y c L : Row}
    (psd : ∀ a b, 0 ≤ M.q a b) (hy : ∀ i, 0 ≤ Y i)
    {a b u v s t z : ℝ} (ha : u ≤ a) (ha' : a ≤ v) (hb : s ≤ b) (hb' : b ≤ t)
    (us : M.q u s ≤ z) (ut : M.q u t ≤ z) (vs : M.q v s ≤ z) (vt : M.q v t ≤ z)
    (hl : ∀ i, L i ≤ lowerRow k u s z i) (hc : Compatible c L)
    (hrow : evalRow (gramRow k M a b) Y ≤ 0) : evalRow c Y ≤ 0 :=
  transfer ((halfLines c L).mpr hc)
    (fun i => (hl i).trans (lower_le k ha hb (corners psd ha ha' hb hb' us ut vs vt) i))
    hy hrow

/-- The half-line branch of the catalogue, with the two admissible Gram choices. -/
theorem supportBox {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ]
    {l : ℝ} (hl : 0 < l) {n : ℝ → ℝ}
    (hn : MeasureTheory.MemLp n 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (hn0 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), 0 ≤ n x)
    (hμ : μ = MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (n x)))
    {Y c L : Row} (hy : ∀ i, 0 ≤ Y i) (h0 : Y 0 = 1)
    (hD : Y 5 = ∫ x, n x ^ 2) (hC : Y 6 = energy l μ)
    (hG : Y 9 = ∫ x, test 0 x ∂μ) (hT : Y 11 = ∫ x, test 2 x ∂μ)
    {M : Gram} {k : Fin 19} (kind : (k = 5 ∧ M = mass) ∨ (k = 6 ∧ M = kernel l))
    {a b u v s t z : ℝ} (ha : u ≤ a) (ha' : a ≤ v) (hb : s ≤ b) (hb' : b ≤ t)
    (us : M.q u s ≤ z) (ut : M.q u t ≤ z) (vs : M.q v s ≤ z) (vt : M.q v t ≤ z)
    (lo : ∀ i, L i ≤ lowerRow k u s z i) (hc : Compatible c L) : evalRow c Y ≤ 0 := by
  have h := actualRows hl hn hn0 hμ h0 hD hC hG hT a b
  rcases kind with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact boxTransfer (fun x y => (both_psd hl x y).1) hy ha ha' hb hb' us ut vs vt lo hc h.1
  · exact boxTransfer (fun x y => (both_psd hl x y).2) hy ha ha' hb hb' us ut vs vt lo hc h.2

#print axioms boxTransfer
#print axioms supportBox
end Unified.Theory02
