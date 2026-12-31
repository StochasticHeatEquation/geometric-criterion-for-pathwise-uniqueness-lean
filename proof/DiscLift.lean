import DiscBounds
open CertStream Unified.Local19 Finset Metric
noncomputable section
namespace CertDisc
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def Side (r : Bool) (x : ℝ) : Prop := if r then 2/5 ≤ x else x ≤ 2/5

theorem realA (r : Bool) (x : ℝ) (h : Side r x) :
    A r x = (CertRows.shape x : ℂ) := by
  unfold Side at h
  unfold A K CertRows.shape
  cases r
  · simp at h
    simp [h]
  · simp at h
    by_cases he : x ≤ 2/5
    · have e := le_antisymm he h
      subst x
      norm_num
    · simp [he]

theorem realW (r : Bool) (j i : ℕ) (hj : j < 15) (x y : ℝ) (h : Side r x) :
    W r j i x y = (CertStream.weight j x y i : ℂ) := by
  unfold W atom CertStream.weight CertRows.coeff
  rw [realA r x h]
  unfold K D
  interval_cases j <;> simp [P,CertRows.P,apply_ite Complex.ofReal]

theorem hol {x y : ℂ → ℂ} {t : ℂ} (hx : AnalyticAt ℂ x t) (hy : AnalyticAt ℂ y t)
    (h : Safe (x t) (y t)) (r : Bool) (j i : ℕ) (hj : j < 15) :
    AnalyticAt ℂ (fun z => W r j i (x z) (y z)) t := by
  have h0 : x t ≠ 0 := norm_pos_iff.mp (by linarith [h.xlo])
  have h1 : D (x t) (y t) ≠ 0 := norm_pos_iff.mp (by linarith [h.dlo])
  have hk : AnalyticAt ℂ (fun z => K (x z)) t := by unfold K; fun_prop (disch := assumption)
  have ha : AnalyticAt ℂ (fun z => A r (x z)) t := by
    cases r <;> simp only [A,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have hd : AnalyticAt ℂ (fun z => D (x z) (y z)) t := by unfold D; fun_prop
  unfold W atom
  interval_cases j <;> simp only [P] <;> fun_prop (disch := first | assumption | positivity | exact mul_ne_zero (by norm_num) h1)

variable {X Y : Panel}
theorem discs {r : Bool} (hX : X.interval ⊆ globalX.interval) (hY : Y.interval ⊆ globalBeta.interval)
    (side : ∀ x ∈ X.interval, Side r x) (j : ℕ) (hj : j < 15) : Discs X Y j := by
  refine ⟨hX,hY,?_,?_,?_,?_⟩
  · intro y hy x hx
    have g := @safeX x y (hX hx) (hY hy)
    refine ⟨fun i z => W r j i z y,?_,?_,?_⟩
    · intro i t ht
      exact hol (x := fun z => z) (y := fun _ => y) (by fun_prop) (by fun_prop) (g ht) r j i hj
    · intro z hz
      exact (bounds (g hz) r hj).1
    · intro t ht _ i
      exact realW r j i hj t y (side t ht)
  · intro x hx y hy
    have g := @safeY x y (hX hx) (hY hy)
    refine ⟨fun i z => W r j i x z,?_,?_,?_⟩
    · intro i t ht
      exact hol (x := fun _ => x) (y := fun z => z) (by fun_prop) (by fun_prop) (g ht) r j i hj
    · intro z hz
      exact (bounds (g hz) r hj).1
    · intro t ht _ i
      exact realW r j i hj x t (side x hx)
  · intro y hy x hx
    have g := @safeX x y (hX hx) (hY hy)
    refine ⟨fun i z => W r j (9+i.val) z y,?_,?_,?_⟩
    · intro i t ht
      exact hol (x := fun z => z) (y := fun _ => y) (by fun_prop) (by fun_prop) (g ht) r j (9+i.val) hj
    · intro z hz
      exact (bounds (g hz) r hj).2
    · intro t ht _ i
      exact realW r j (9+i.val) hj t y (side t ht)
  · intro x hx y hy
    have g := @safeY x y (hX hx) (hY hy)
    refine ⟨fun i z => W r j (9+i.val) x z,?_,?_,?_⟩
    · intro i t ht
      exact hol (x := fun _ => x) (y := fun z => z) (by fun_prop) (by fun_prop) (g ht) r j (9+i.val) hj
    · intro z hz
      exact (bounds (g hz) r hj).2
    · intro t ht _ i
      exact realW r j (9+i.val) hj x t (side x hx)
#print axioms discs
end CertDisc
