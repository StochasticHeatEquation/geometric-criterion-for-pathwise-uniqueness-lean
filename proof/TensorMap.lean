import Conversion
noncomputable section
open Finset Unified.Theory06 Unified.Local19
namespace CertConversion
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def unit (p : Panel) := node 0 1 p.n
def localPt (p : Panel) (x : ℝ) := (x-p.lo)/p.width
def convertRow (p : Panel) (y : Fin p.n → ℝ) (k : ℕ) := ∑ i, y i * column (unit p) i k

theorem unit_mem {p : Panel} {x : ℝ} (hx : x ∈ p.interval) : UnitPt (localPt p x) := by
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) p.width_pos.le,
    (div_le_iff₀ p.width_pos).mpr (by unfold Panel.width; linarith [hx.2])⟩

theorem card_eq (p : Panel) (i : Fin p.n) (x : ℝ) :
    p.cardinal x i = (∏ j ∈ univ.erase i, (localPt p x-unit p j)) /
      (∏ j ∈ univ.erase i, (unit p i-unit p j)) := by
  have he (j : Fin p.n) : p.point j = p.lo + p.width * unit p j := by
    unfold Panel.point unit node Panel.width
    ring
  have hs (j : Fin p.n) : x-p.point j = p.width * (localPt p x-unit p j) := by
    rw [he]
    unfold localPt
    field_simp [p.width_pos.ne']
    <;> ring
  have ht (j : Fin p.n) : p.point i-p.point j = p.width * (unit p i-unit p j) := by
    rw [he,he]
    ring
  unfold Panel.cardinal
  simp_rw [hs,ht]
  rw [prod_mul_distrib,prod_mul_distrib]
  exact mul_div_mul_left _ _ (prod_ne_zero_iff.mpr (fun _ _ => p.width_pos.ne'))

theorem convertRow_eval (p : Panel) (y : Fin p.n → ℝ) (x : ℝ) :
    curve (p.n-1) (localPt p x) (convertRow p y) = p.fit y x := by
  unfold convertRow
  rw [contract,p.fit_sum]
  apply sum_congr rfl
  intro i _
  rw [← card_eq,← p.cardinal_row,mul_comm]

theorem commute (n : ℕ) (v : ℝ) {ι : Type} [Fintype ι] (a : ι → ℝ) (b : ι → ℕ → ℝ) :
    curve n v (fun k => ∑ i, b i k * a i) = ∑ i, curve n v (b i) * a i := by
  simp only [binomial,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

def convert2 (X Y : Panel) (y : Fin X.n → Fin Y.n → ℝ) (i j : ℕ) :=
  convertRow X (fun r => convertRow Y (y r) j) i

theorem convert2_eval (X Y : Panel) (y : Fin X.n → Fin Y.n → ℝ) (x β : ℝ) :
    curve (X.n-1) (localPt X x) (fun i =>
      curve (Y.n-1) (localPt Y β) (convert2 X Y y i)) = fit2 X Y y x β := by
  have h (i : ℕ) : curve (Y.n-1) (localPt Y β) (convert2 X Y y i) =
      convertRow X (fun r => Y.fit (y r) β) i := by
    have he := commute (Y.n-1) (localPt Y β) (fun r => column (unit X) r i)
      (fun r => convertRow Y (y r))
    simp_rw [convertRow_eval] at he
    exact he
  simp_rw [h]
  exact convertRow_eval X _ _

def convert3 (V X Y : Panel) (y : Fin X.n → Fin Y.n → Fin V.n → ℝ) (k i j : ℕ) :=
  convertRow V (fun r => convert2 X Y (fun s t => y s t r) i j) k

theorem convert3_eval (V X Y : Panel) (y : Fin X.n → Fin Y.n → Fin V.n → ℝ)
    (v x β : ℝ) (hv : V.n = 22) :
    CertTree.fit (X.n-1) (Y.n-1) (localPt V v) (localPt X x) (localPt Y β) (convert3 V X Y y) =
    fit2 X Y (fun s t => V.fit (y s t) v) x β := by
  let q := fun r => convert2 X Y (fun s t => y s t r)
  have he (k i : ℕ) : curve (Y.n-1) (localPt Y β) (convert3 V X Y y k i) =
      ∑ r, curve (Y.n-1) (localPt Y β) (q r i) * column (unit V) r k :=
    commute _ _ (fun r => column (unit V) r k) (fun r => q r i)
  have hx (k : ℕ) : curve (X.n-1) (localPt X x) (fun i =>
      curve (Y.n-1) (localPt Y β) (convert3 V X Y y k i)) =
      convertRow V (fun r => fit2 X Y (fun s t => y s t r) x β) k := by
    simp_rw [he]
    rw [commute (X.n-1) (localPt X x) (fun r => column (unit V) r k)
      (fun r i => curve (Y.n-1) (localPt Y β) (q r i))]
    unfold q convertRow
    simp_rw [convert2_eval]
  unfold CertTree.fit
  simp_rw [hx]
  rw [show 21 = V.n-1 by omega,convertRow_eval]
  unfold fit2
  simp only [Panel.fit_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

#print axioms convertRow_eval
#print axioms convert2_eval
#print axioms convert3_eval
end CertConversion
