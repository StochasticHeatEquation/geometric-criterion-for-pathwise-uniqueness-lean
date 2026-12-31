import StreamLeaf
open CertBoxes CertLiteral CertZero Unified.Theory06 Unified.Local19 SHEUnified.R1
noncomputable section
namespace CertStream
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {x β v : ℝ}

def row (b : Box) := CertRows.coeff (fields (B b) (d b))
def allowance (b : Box) := CertRows.err (variation (B b) (L b) (N b) (1/2^30))
theorem zero_variation (b : Box) (j : ℕ) (hj : j < 15)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval)
    (hv : 0 ≤ v) (hu : v ≤ 1/2^30) :
    |row b j v x β - row b j 0 x β| ≤ allowance b j := by
  have h1 : x ∈ Set.Icc (1/3:ℝ) (1633/4000) := hx
  have h2 : β ∈ Set.Icc (0:ℝ) (1/2) := hb
  apply CertRows.panel_variation h1.1 h1.2 h2.1 h2.2 _ j hj
  intro i hi
  have hv' : UnitPt v := ⟨hv,hu.trans (by norm_num)⟩
  have hl : 0 ≤ L b i := (abs_nonneg _).trans (lm b i 0 (by decide))
  unfold fields variation
  by_cases ht : i < 9
  · simp only [ite_eq_left ht]
    exact zero_R hv' hu hx hb (le_trans (by positivity) (nm b i 1 le_rfl (by decide)))
      (dz b i ht) (nm b i) hl (lm b i)
  · simp only [ite_eq_right ht,add_zero]
    exact CertOrdinary.zero_polynomial hv' hu hl (B b i) (lm b i)

def readF (b : Box) (D : TableArray ℤ) (r : Fin 55) (k : Fin 22) (x β : ℝ) (i : ℕ) :=
  if i < 9 then bernsteinValue (N := 19) (at19 (B b i)) (amplitudeNode r k) -
    readColumns D r k (at19 (d b i)) x β
  else curve 19 (amplitudeNode r k) (B b i)

def node (b : Box) (D : TableArray ℤ) (r : Fin 55) (k : Fin 22) :=
  CertRows.coeff (fun _ => readF b D r k)

def noise (t : ℝ) (i : ℕ) := if i < 9 then t else 0
theorem charge {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (hj : j < 15) :
    CertRows.err (noise t) j ≤ 7*t := by
  interval_cases j <;> norm_num [CertRows.err,noise] <;> linarith

theorem table_variation {D : TableArray ℤ} (test : CertDown.Test D)
    (n : ℕ) (hn : n < 35) (r : Fin 55) (k : Fin 22) (j : ℕ) (hj : j < 15)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    |row (box n) j (amplitudeNode r k) x β - node (box n) D r k j (amplitudeNode r k) x β| ≤
      7*(1.55/10^12*M (box n)) := by
  have h1 : x ∈ Set.Icc (1/3:ℝ) (1633/4000) := hx
  have h2 : β ∈ Set.Icc (0:ℝ) (1/2) := hb
  have h0 : 0 < M (box n) := lt_of_lt_of_le zero_lt_one (M_bounds n hn).1
  refine le_trans ?_ (charge (t := 1.55/10^12*M (box n)) (by positivity) j hj)
  apply CertRows.panel_variation h1.1 h1.2 h2.1 h2.2 _ j hj
  intro i hi
  unfold fields readF noise
  by_cases h : i < 9
  · simp only [ite_eq_left h,R,sub_sub_sub_cancel_left]
    rw [abs_sub_comm]
    have hc := ((M_spec (box n) _).mp le_rfl).2.1 ⟨i,h⟩
    have he := CertDown.table test r k (at19 (d (box n) i)) (M := M (box n))
      (fun l => by unfold at19 d; rw [dite_eq_left h]; exact hc.2 l.val (by omega)) hx hb
    exact he
  · simp [h]
#print axioms zero_variation
#print axioms table_variation
end CertStream
