import RowError
open CertBoxes CertLiteral CertZero Unified.Theory06 Unified.Local19 SHEUnified.R1 Finset
noncomputable section
namespace CertStream
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

def family (b : Box) : ControlFamily (M b) where
  B i := at19 (A19 b i)
  D i := at19 (DA19 b i)
  J i := at19 (J19 b i)
  boundB i j := (((M_spec b _).mp le_rfl).2.1 i).1 j.val (by omega)
  boundD i j := (((M_spec b _).mp le_rfl).2.1 i).2 j.val (by omega)
  boundJ i j := ((M_spec b _).mp le_rfl).2.2 i j.val (by omega)

def weight (j : ℕ) (x β : ℝ) (i : ℕ) :=
  CertRows.coeff (fun _ _ _ k => if k = i then 1 else 0) j 0 x β
def wa (j : ℕ) (x β : ℝ) (i : Fin 9) := weight j x β i
def wd (j : ℕ) (x β : ℝ) (i : Fin 8) := weight j x β (9+i.val)

theorem decompose (F : ℝ → ℝ → ℝ → ℕ → ℝ) (j : ℕ) (hj : j < 15) (v x β : ℝ) :
    CertRows.coeff F j v x β =
      (∑ i : Fin 9, wa j x β i * F v x β i) +
      ∑ i : Fin 8, wd j x β i * F v x β (9+i.val) := by
  unfold wa wd weight CertRows.coeff
  interval_cases j <;> norm_num [Fin.sum_univ_succ,CertRows.P] <;> ring

variable {X Y : Panel}
structure Analytic (X Y : Panel) (j : ℕ) where
  subX : X.interval ⊆ globalX.interval
  subY : Y.interval ⊆ globalBeta.interval
  mass : ∀ x ∈ X.interval, ∀ y ∈ Y.interval, ∑ i, |wa j x y i| ≤ 12
  firstX : ∀ y ∈ Y.interval, MultiplierDiscs X.interval (fun i x => wa j x y i) 0.28 250
  firstY : ∀ x ∈ X.interval, MultiplierDiscs Y.interval (fun i y => wa j x y i) 0.8 250
  secondX : ∀ y ∈ Y.interval, MultiplierDiscs X.interval (fun i x => wd j x y i) 0.28 40
  secondY : ∀ x ∈ X.interval, MultiplierDiscs Y.interval (fun i y => wd j x y i) 0.8 40
def actual {j : ℕ} (p : Analytic X Y j) : BoxRow X Y :=
  ⟨p.subX,p.subY,wa j,wd j,p.mass,p.firstX,p.firstY,p.secondX,p.secondY⟩

theorem actual_row (b : Box) {j : ℕ} (hj : j < 15) (p : Analytic X Y j)
    {v x β : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ X.interval) (hb : β ∈ Y.interval) :
    row b j v x β = (actual p).value (family b) v x β := by
  unfold row
  rw [decompose _ _ hj,BoxRow.formula]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    have hi := i.isLt
    simp only [actual,family,fields,ite_eq_left hi,R,B,d,dite_eq_left hi,Fin.eta,
      controlPoly_eval,paper_transform19 _ hv (p.subX hx) (p.subY hb)]
  · apply sum_congr rfl
    intro i _
    have hi : ¬ 9+i.val < 9 := by omega
    have ht : 9+i.val < 17 := by omega
    simp only [actual,family,fields,ite_eq_right hi,B,dite_eq_right hi,dite_eq_left ht,
      controlPoly_eval,value_curve]
    congr 3
    all_goals first | omega | apply Fin.ext; simp

#print axioms family
#print axioms decompose
#print axioms actual_row
end CertStream
