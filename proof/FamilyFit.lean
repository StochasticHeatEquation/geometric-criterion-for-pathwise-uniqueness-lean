import Family
open CertBoxes CertLiteral CertZero Unified.Theory06 Unified.Local19 SHEUnified.R1 Finset
noncomputable section
namespace CertStream
set_option maxHeartbeats 410000
set_option maxRecDepth 8192
variable {X Y : Panel} {j : ℕ} {D : TableArray ℤ}
theorem actual_node (b : Box) (hj : j < 15) (p : Analytic X Y j)
    (test : CertDown.Test D) (r : Fin 55) (k : Fin 22) (v x β : ℝ) :
    node b D r k j v x β =
    (actual p).read (family b) (matrixTable (CertDown.pass test)) r x β k := by
  let q := matrixTable (CertDown.pass test)
  have e : q.entries = D := rfl
  have h (c : Fin 20 → ℝ) : readColumns D r k c x β = q.read r k c x β := by
    rw [← e]; exact read_columns_eq q r k c x β
  unfold node
  rw [decompose _ _ hj]
  unfold BoxRow.read BoxRow.raw
  rw [Polynomial.eval_add,controlRow_eval,controlRow_eval]
  simp only [neg_mul,sum_neg_distrib]
  rw [← sub_eq_add_neg,add_sub_right_comm]
  apply congrArg₂ (· + ·)
  · rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hi := i.isLt
    simp only [actual,family,readF,ite_eq_left hi,B,d,dite_eq_left hi,Fin.eta,
      controlPoly_eval,h,mul_sub]
    try rfl
  · apply sum_congr rfl
    intro i _
    have hi : ¬ 9+i.val < 9 := by omega
    have ht : 9+i.val < 17 := by omega
    simp only [actual,family,readF,ite_eq_right hi,B,dite_eq_right hi,dite_eq_left ht,
      controlPoly_eval,value_curve]
    congr 3
    exact Fin.ext (by simp)

theorem envelope_actual (b : Box) (hj : j < 15) (p : Analytic X Y j)
    (test : CertDown.Test D) (r : Fin 55) {v x β : ℝ}
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval) (hv : v ∈ (positivePanel r).interval) :
    |row b j v x β - fit2 X Y (fun i l => (positivePanel r).fit
      (fun k => node b D r k j (amplitudeNode r k) (X.point i) (Y.point l)) v) x β| ≤
      envelope X Y (M b) tableTolerance := by
  rw [actual_row b hj p (BoxRow.panel_mem r hv) hx hb]
  have he : (fun (i : Fin X.n) (l : Fin Y.n) => (positivePanel r).fit
      (fun k => node b D r k j (amplitudeNode r k) (X.point i) (Y.point l)) v) =
      (fun i l => (positivePanel r).fit
      ((actual p).read (family b) (matrixTable (CertDown.pass test)) r (X.point i) (Y.point l)) v) := by
    funext i l
    apply congrArg (fun f => (positivePanel r).fit f v)
    funext k
    exact actual_node b hj p test r k (amplitudeNode r k) (X.point i) (Y.point l)
  rw [he]
  exact CertOrdinary.matrix_envelope (actual p) (family b) (CertDown.pass test) r hx hb hv

theorem envelope_zero (n : ℕ) (hn : n < 35) (hj : j < 15) (p : Analytic X Y j)
    {v x β : ℝ} (hx : x ∈ X.interval) (hb : β ∈ Y.interval)
    (hv : 0 ≤ v) (hu : v ≤ 1/2^30) :
    |row (box n) j v x β - fit2 X Y (fun i l => row (box n) j 0 (X.point i) (Y.point l)) x β| ≤
      allowance (box n) j + envelope X Y (M (box n)) tableTolerance := by
  have hM : 0 ≤ M (box n) := zero_le_one.trans (M_bounds n hn).1
  have hv0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h := zero_variation (box n) j hj (p.subX hx) (p.subY hb) hv hu
  rw [actual_row _ hj p hv0 hx hb] at h
  have g := zero_panel_envelope hM ((actual p).discs (family (box n)) hv0) hx hb h
  have he (i l) := actual_row (box n) hj p hv0 (X.point_mem i) (Y.point_mem l)
  simp_rw [he]
  refine g.trans (add_le_add le_rfl (le_add_of_nonneg_right ?_))
  unfold Panel.cost ampTolerance tableTolerance
  positivity
#print axioms actual_node
#print axioms envelope_actual
#print axioms envelope_zero
end CertStream
