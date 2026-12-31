import Unified.Theory07.Perturb

open Real
noncomputable section
namespace Unified.Theory07
abbrev SupportRow := Fin 19 → ℝ

def slot (k : Fin 19) (c : ℝ) : SupportRow := fun i => if k = i then c else 0

theorem eval_slot (k : Fin 19) (c : ℝ) (Y : SupportRow) :
    (∑ i, slot k c i * Y i) = c * Y k := by
  simp [slot, ite_mul]

def testS (b : ℝ) := (2/(119/100))/(1+b^2)
def testM (b : ℝ) := (b^2/(1+b^2))/(1+(π-arctan b)/b)

def energyRow (b : ℝ) : SupportRow := fun i =>
  slot 6 1 i - slot 5 (testS b) i - slot 0 (testM b) i

/-- Only columns 0,1,2,5,6,8,9,13 can be nonzero. The parameter u denotes u₀. -/
def perturbRow (b q p y u a : ℝ) : SupportRow :=
  let τ := y/u
  let η := 1-y
  let s := testS b
  let M := testM b
  let d := τ^2/(2*η)
  fun i =>
    slot 0 (-M*(1+d*u^2)-s*phiZero*a*linOffset p y u) i +
    slot 1 (2*M*(τ+d*u)+s*phiZero*a*linSlope p y) i +
    slot 2 (-M*τ^2) i + slot 5 (-s) i + slot 6 (2*η-η^2) i +
    slot 8 (-2*η*τ) i + slot 9 (-s*phiZero*Lzero a q p) i + slot 13 (-M*d) i

theorem eval_perturbRow (b q p y u a : ℝ) (Y : SupportRow) (h : Y 0 = 1) :
    let τ := y/u
    let η := 1-y
    (∑ i, perturbRow b q p y u a i * Y i) =
      (2*η-η^2)*Y 6 - 2*η*τ*Y 8 -
      testM b*(1-2*τ*Y 1+τ^2*Y 2+τ^2*(Y 13-2*u*Y 1+u^2)/(2*η)) - testS b*Y 5 +
      testS b*phiZero*(a*(linSlope p y*Y 1-linOffset p y u)-Lzero a q p*Y 9) := by
  simp only [perturbRow,add_mul,Finset.sum_add_distrib,eval_slot,h]
  ring

variable {n : ℝ → ℝ} {β p q y u b a : ℝ} {Y : SupportRow}

theorem energyRow_valid (hb : 0 < b) (hn : Density n)
    (h0 : Y 0 = 1) (h5 : Y 5 = diag n) (h6 : Y 6 = interaction (119/100) n n) :
    (∑ i, energyRow b i * Y i) ≤ 0 := by
  simp only [energyRow,sub_mul,Finset.sum_sub_distrib,eval_slot,h0,h5,h6,one_mul,mul_one]
  exact cert_energy_test hb hn

/-- Arbitrary unused coordinates. Every active coordinate refers to the same density. -/
theorem perturbRow_valid (hb : 0 < b) (hn : Density n)
    (hq : 0 ≤ q) (hqb : q ≤ β) (hbp : β ≤ p) (hp : p ≤ 1/2)
    (hy : 0 < y) (hy' : y < 1) (hu : 0 < u) (ha : 0 < a) (hs : linSlope p y ≤ 1)
    (h0 : Y 0 = 1) (h1 : Y 1 = avg n (zeta phiZero β n)) (h2 : Y 2 = (Y 1)^2)
    (h5 : Y 5 = diag n) (h6 : Y 6 = interaction (119/100) n n)
    (h8 : Y 8 = coupling (119/100) n (zeta phiZero β n)) (h9 : Y 9 = avg n gauss)
    (h13 : Y 13 = second n (zeta phiZero β n)) :
    (∑ i, perturbRow b q p y u a i * Y i) ≤ 0 := by
  rw [eval_perturbRow b q p y u a Y h0,h2,h1,h5,h6,h8,h9,h13]
  exact cert_support_test hb hn hq hqb hbp hp hy hy' hu ha hs

#print axioms eval_slot
#print axioms eval_perturbRow
#print axioms energyRow_valid
#print axioms perturbRow_valid
#check perturbRow_valid
end Unified.Theory07
