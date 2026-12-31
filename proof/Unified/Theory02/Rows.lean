import Unified.Theory02.Gram
import Unified.Theory02.Support

noncomputable section
open scoped InnerProductSpace Real
namespace Unified.Theory02

/-- cert-data uses zero-based columns 0, 5, 6, 9 and 11 for 1, D, C, G and T. -/
def col (k : Fin 19) (x : ℝ) : Row := fun i => if k = i then x else 0

def gramRow (k : Fin 19) (M : Gram) (a b : ℝ) : Row :=
  fun i => col 9 (2*a) i + col 11 (2*b) i - col 0 (M.q a b) i - col k 1 i

theorem evalCol (k : Fin 19) (x : ℝ) (Y : Row) :
    (∑ i, col k x i * Y i) = x * Y k := by
  simp [col, ite_mul]

theorem evalGram (k : Fin 19) (M : Gram) (a b : ℝ) (Y : Row) (h : Y 0 = 1) :
    evalRow (gramRow k M a b) Y = 2*(a*Y 9 + b*Y 11) - M.q a b - Y k := by
  simp only [evalRow, gramRow, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, evalCol, h]
  ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivative vectors are -xg and 2xg - x³g. -/
theorem derivativeEntries {u v : E}
    (h2 : ⟪u,u⟫_ℝ = √π/2) (h4 : ⟪u,v⟫_ℝ = 3*√π/4)
    (h6 : ⟪v,v⟫_ℝ = 15*√π/8) :
    Entries derivGram (-u) ((2:ℝ) • u - v) := by
  constructor <;>
    simp only [inner_neg_left, inner_neg_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u v,
      h2, h4, h6, derivGram] <;> ring

/-- On the two tests, evaluate the Sobolev inner product by its two integrals. -/
theorem kernelEntries {l : ℝ} {g t u v : E} {p q : F}
    (hm : Entries mass g t) (hd : Entries derivGram u v)
    (h00 : ⟪p,p⟫_ℝ = (⟪u,u⟫_ℝ + l^2*⟪g,g⟫_ℝ)/(2*l))
    (h01 : ⟪p,q⟫_ℝ = (⟪u,v⟫_ℝ + l^2*⟪g,t⟫_ℝ)/(2*l))
    (h11 : ⟪q,q⟫_ℝ = (⟪v,v⟫_ℝ + l^2*⟪t,t⟫_ℝ)/(2*l)) :
    Entries (kernel l) p q := by
  constructor <;> simp only [h00, h01, h11, hm.xx, hm.xy, hm.yy,
    hd.xx, hd.xy, hd.yy, kernel] <;> ring

theorem twoRows {l : ℝ} {Y : Row} (h0 : Y 0 = 1)
    {g t n : E} {p q f : F} (hm : Entries mass g t) (hk : Entries (kernel l) p q)
    (hg : ⟪g,n⟫_ℝ = Y 9) (ht : ⟪t,n⟫_ℝ = Y 11) (hn : ‖n‖^2 = Y 5)
    (hp : ⟪p,f⟫_ℝ = Y 9) (hq : ⟪q,f⟫_ℝ = Y 11) (hf : ‖f‖^2 = Y 6)
    (a b : ℝ) :
    evalRow (gramRow 5 mass a b) Y ≤ 0 ∧
    evalRow (gramRow 6 (kernel l) a b) Y ≤ 0 := by
  rw [evalGram _ _ _ _ _ h0, evalGram _ _ _ _ _ h0]
  exact ⟨projection hm hg ht hn a b, projection hk hp hq hf a b⟩

theorem integerRow {Y c : Row} (hy : ∀ i, 0 ≤ Y i) (hc : evalRow c Y ≤ 0)
    (a L : Fin 19 → ℤ) (e : ℕ)
    (h : ∀ i, a i * (2:ℤ)^224 ≤ L i * 2^e)
    (encl : ∀ i, (L i : ℝ) / 2^224 ≤ c i) :
    evalRow (fun i => (a i : ℝ)) Y ≤ 0 :=
  transfer (floorScale a L e 224 h) encl hy hc

#print axioms derivativeEntries
#print axioms kernelEntries
#print axioms twoRows
#print axioms integerRow
end Unified.Theory02
