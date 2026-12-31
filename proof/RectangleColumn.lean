import RectangleSize
open Real Finset
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {h : ℝ}

def rowC (p : ℝ) := (4:ℝ)^(1-p)/(1-p)
def columnC (b r p q : ℝ) := 4 * coef b r * rowC (q+r) * rowC p
lemma coef_pos (b r : ℝ) : 0 < coef b r :=
  lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans (le_max_left ..))

set_option maxHeartbeats 800000
theorem column (hh : 0 < h) (hu : h ≤ 1) {p q r : ℝ} (b : ℝ)
    (hp : 0 ≤ p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q+r < 1) (hr : 0 < r)
    (j : Label h) :
    let s := fun i : Label h => t i - h.toNNReal
    (∑ i : Label h, if s j ≤ s i then
      kernel t x h (p+2*q) i j * timeCost b r h (t i) (s j) else 0) ≤ columnC b r p q := by
  let s := fun i : Label h => t i - h.toNNReal
  let S := univ.filter fun i : Label h => s j ≤ s i
  let U := range (nt h) ×ˢ (range (nx h) ×ˢ (univ : Finset Bool))
  let e := fun i : Label h => off j.val i.val
  let f := fun u : ℕ × ℕ × Bool =>
    (2*coef b r) * term (h/2) (q+r) u.1 * term (√h) p u.2.1
  have cp := coef_pos b r
  have hinj : Set.InjOn e ↑S := by
    intro i hi k hk he
    exact Subtype.ext (off_inj hh hu (grid h) j.val
      (mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩)
      (mem_filter.mpr ⟨k.property,(mem_filter.mp hk).2⟩) he)
  have sub : S.image e ⊆ U := by
    intro u h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have hi := i.property
    have hj := j.property
    simp only [U,e,off,grid,mem_product,mem_range,mem_univ,and_true] at hi hj ⊢
    omega
  dsimp only
  rw [← sum_filter]
  refine (sum_le_sum_of_injOn (g:=f) e hinj sub ?_ ?_).trans ?_
  · intro i hi
    obtain ⟨a,c,d'⟩ := bounds hh hu (i:=i.val) (j:=j.val) (mem_filter.mp hi).2
    have hfac := mul_le_mul_of_nonneg_left (factor hh hp hq hr a c d') cp.le
    unfold kernel timeCost f e t x
    unfold startT at hfac
    unfold d at hfac ⊢
    convert hfac using 1 <;> ring
  · intro u _ _
    unfold f term
    positivity
  · have a := row (half_pos hh) (add_nonneg hq hr.le) hq' (sizes hh hu).1
    have b' := row (sqrt_pos.mpr hh) hp hp' (sizes hh hu).2.1
    have eq : ∑ u ∈ U, f u = 4 * coef b r * (∑ i ∈ range (nt h), term (h/2) (q+r) i)
        * ∑ j ∈ range (nx h), term (√h) p j := by
      unfold U f
      rw [sum_product]
      simp_rw [sum_product, sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
      rw [mul_sum (a:=4*coef b r),sum_mul]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by push_cast; ring)
    rw [eq]
    have pos : 0 ≤ rowC (q+r) := div_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) b'
      (sum_nonneg (fun j _ => by unfold term; positivity)) (mul_nonneg (by positivity) pos)

#print axioms column
end RectangleScreen
