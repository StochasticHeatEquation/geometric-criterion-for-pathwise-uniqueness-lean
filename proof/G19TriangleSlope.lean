import G19TriangleData
import G19KilledClock

open MeasureTheory Set Unified
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab
namespace Range
variable (r : Range) {x y M p : ℝ} {k : ℕ}

/-- A power below one is estimated at the larger endpoint. The zero input
is handled separately, including the exponent zero. -/
theorem subunit (hp : p ≤ 1) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : 0 < x) :
    x^p - y^p ≤ x^(p-1) * (x-y) := by
  have he : x^(p-1)*x = x^p := by
    rw [Real.rpow_sub_one hx.ne',div_mul_cancel₀ _ hx.ne']
  have he' : x^(p-1)*y ≤ y^p := by
    rcases hy.eq_or_lt with h|h
    · rw [← h,mul_zero]
      exact Real.rpow_nonneg le_rfl _
    have b := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h hyx
      (sub_nonpos.mpr hp)) hy
    rwa [Real.rpow_sub_one h.ne',div_mul_cancel₀ _ h.ne'] at b
  rw [mul_sub,he]
  linarith

theorem power_slope (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ M) :
    x^r.j-y^r.j ≤ 2*M^(r.j-1)*(x-y) := by
  rcases (hy.trans hyx).eq_or_lt with e|pos
  · have a := le_antisymm hy (hyx.trans_eq e.symm)
    rw [← a,← e]
    simp
  have pp := sub_nonneg.mpr r.hj
  have a := Real.rpow_le_rpow hy hyx pp
  have b := Real.rpow_le_rpow pos.le hx pp
  have hs := subunit (show r.j-1 ≤ 1 by linarith [r.hj']) hy hyx pos
  have hu := mul_le_mul_of_nonneg_left hs pos.le
  have ex : x*x^(r.j-1) = x^r.j := by
    rw [Real.rpow_sub_one pos.ne',mul_div_cancel₀ _ pos.ne']
  have ey : y*y^(r.j-1) = y^r.j := by
    rw [mul_comm,← Real.rpow_add_one' hy (show r.j-1+1 ≠ 0 by linarith [r.hj]),
      sub_add_cancel]
  have eq : x*x^(r.j-1-1) = x^(r.j-1) := by
    rw [Real.rpow_sub_one pos.ne',mul_div_cancel₀ _ pos.ne']
  rw [← mul_assoc,eq] at hu
  have h₁ := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hyx)
  have h₂ := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hyx)
  linarith

def slope (k : ℕ) : ℝ :=
  (1/(k:ℝ))^(r.α⁻¹-1) * (2*(2*(k:ℝ))^(r.j-1))

theorem slope_nn (k : ℕ) : 0 ≤ r.slope k := by
  unfold slope
  positivity

theorem cap_step (h : y ≤ x) (k : ℕ) :
    min (max x 0) (k:ℝ) - min (max y 0) (k:ℝ) ≤ x-y := by
  by_cases b : max y 0 ≤ (k:ℝ)
  · rw [min_eq_left b]
    have h₁ := min_le_left (max x 0) (k:ℝ)
    rcases le_total 0 x with a|a
    · rw [max_eq_left a] at h₁ ⊢
      linarith [le_max_left y (0:ℝ)]
    · rw [max_eq_right a] at h₁ ⊢
      linarith [le_max_right y (0:ℝ)]
  · rw [min_eq_right (not_le.mp b).le]
    linarith [min_le_right (max x 0) (k:ℝ)]

/-- Uniformity in the lower density is essential for the product
construction. No positivity bound for either density is needed. -/
theorem ordered_slope (hk : 0 < k) (z u : ℝ) (h : y ≤ x) :
    0 ≤ r.actual k z u x - r.actual k z u y ∧
      r.actual k z u x - r.actual k z u y ≤ r.slope k * (x-y) := by
  have nn := mul_nonneg (r.slope_nn k) (sub_nonneg.mpr h)
  by_cases hz : |z| ≤ (k:ℝ)
  · let a := min (max u 0) (k:ℝ)
    let b := min (max x 0) (k:ℝ)
    let c := min (max y 0) (k:ℝ)
    let d := 1/(k:ℝ)
    have pd : 0 < d := by unfold d; positivity
    have pa : 0 ≤ a := le_min (le_max_right ..) (Nat.cast_nonneg _)
    have pc : 0 ≤ c := le_min (le_max_right ..) (Nat.cast_nonneg _)
    have cb : c ≤ b := min_le_min (max_le_max h le_rfl) le_rfl
    have ub : a+b ≤ 2*(k:ℝ) := by
      rw [two_mul]
      exact add_le_add (min_le_right ..) (min_le_right ..)
    let U := (a+b)^r.j-a^r.j+d
    let L := (a+c)^r.j-a^r.j+d
    have pj := zero_le_one.trans r.hj
    have dl : d ≤ L := le_add_of_nonneg_left
      (sub_nonneg.mpr (Real.rpow_le_rpow pa (le_add_of_nonneg_right pc) pj))
    have ac : a+c ≤ a+b := add_le_add le_rfl cb
    have lu : L ≤ U := add_le_add
      (sub_le_sub (Real.rpow_le_rpow (add_nonneg pa pc) ac pj) le_rfl) le_rfl
    have pl := pd.trans_le dl
    have su := subunit r.inv_le pl.le lu (pl.trans_le lu)
    have sb := r.power_slope (add_nonneg pa pc) ac ub
    have ud : U-L ≤ 2*(2*(k:ℝ))^(r.j-1)*(x-y) := by
      have t : b-c ≤ x-y := cap_step h k
      have s := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*(2*(k:ℝ))^(r.j-1) by positivity)
      unfold U L
      linarith
    have eu : r.actual k z u x - r.actual k z u y = U^r.α⁻¹ - L^r.α⁻¹ := by
      simp only [actual,if_pos hz,U,L,a,b,c,d]
      ring
    rw [eu]
    refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow pl.le lu r.inv_pos'.le),su.trans ?_⟩
    unfold slope
    rw [mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos pd (dl.trans lu)
      (sub_nonpos.mpr r.inv_le)) ud (sub_nonneg.mpr lu) (Real.rpow_nonneg pd.le _)
  · simp only [actual,if_neg hz,sub_self]
    exact ⟨le_rfl,nn⟩

theorem actual_zero (k : ℕ) (z u : ℝ) : r.actual k z u 0 = 0 := by
  simp [actual,min_eq_left (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem actual_lipschitz (hk : 0 < k) (z u x y : ℝ) :
    |r.actual k z u x - r.actual k z u y| ≤ r.slope k * |x-y| := by
  rcases le_total y x with a|a
  · obtain ⟨hn,he⟩ := r.ordered_slope hk z u a
    rwa [abs_of_nonneg hn,abs_of_nonneg (sub_nonneg.mpr a)]
  · obtain ⟨hn,he⟩ := r.ordered_slope hk z u a
    rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg hn,abs_of_nonneg (sub_nonneg.mpr a)]
    exact he

/-- A clock envelope independent of the stage, even if the lower
density is unbounded. -/
theorem clock_envelope (k : ℕ) (z u v : ℝ) :
    (r.actual k z u v)^r.α ≤ (max u 0 + max v 0)^r.j := by
  let a := min (max u 0) (k:ℝ)
  let b := min (max v 0) (k:ℝ)
  let L := (a+b)^r.j-a^r.j
  let d := 1/(k:ℝ)
  have ha := zero_lt_one.trans r.ha
  have pa : 0 ≤ a := le_min (le_max_right ..) (Nat.cast_nonneg _)
  have pb : 0 ≤ b := le_min (le_max_right ..) (Nat.cast_nonneg _)
  have pd : 0 ≤ d := by unfold d; positivity
  have pj := zero_le_one.trans r.hj
  have pl : 0 ≤ L := sub_nonneg.mpr
    (Real.rpow_le_rpow pa (le_add_of_nonneg_right pb) pj)
  have h : r.actual k z u v ≤ L^r.α⁻¹ := by
    by_cases hz : |z| ≤ (k:ℝ)
    · simp only [actual,if_pos hz]
      change (L+d)^r.α⁻¹-d^r.α⁻¹ ≤ L^r.α⁻¹
      rcases pl.eq_or_lt with h0|hl
      · rw [← h0,zero_add,sub_self]
        exact Real.rpow_nonneg le_rfl _
      have pos := add_pos_of_pos_of_nonneg hl pd
      have hs := subunit r.inv_le pd (le_add_of_nonneg_left pl) pos
      rw [add_sub_cancel_right] at hs
      have he := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hl (le_add_of_nonneg_right pd)
          (sub_nonpos.mpr r.inv_le)) pl
      rw [Real.rpow_sub_one hl.ne',div_mul_cancel₀ _ hl.ne'] at he
      exact hs.trans he
    · simp only [actual,if_neg hz]
      exact Real.rpow_nonneg pl _
  apply le_trans (Real.rpow_le_rpow (r.actual_nonneg ..) h ha.le)
  rw [← Real.rpow_mul pl,inv_mul_cancel₀ ha.ne',Real.rpow_one]
  exact (sub_le_self _ (Real.rpow_nonneg pa r.j)).trans (Real.rpow_le_rpow
    (add_nonneg pa pb) (add_le_add (min_le_left ..) (min_le_left ..)) pj)

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u v : Paths.Field Ω}

def stageMultiplier (k : ℕ) (u v : Paths.Field Ω) : Killed.Field Ω :=
  fun s w y => (r.stageField k u v s w y : ℝ) / (v s w y : ℝ)

theorem factor (hk : 0 < k) (s : ℝ≥0) (w : Ω) (y : ℝ) :
    r.stageMultiplier k u v s w y ∈ Icc 0 (r.slope k) ∧
    r.stageMultiplier k u v s w y * (v s w y : ℝ) =
      (r.stageField k u v s w y : ℝ) := by
  have h := (r.ordered_slope hk y (u s w y) (v s w y).coe_nonneg).2
  rw [r.actual_zero,sub_zero,sub_zero,← r.stage_eq (u:=u) (v:=v) k s w y] at h
  unfold stageMultiplier
  rcases (v s w y).coe_nonneg.eq_or_lt with e|pos
  · rw [← e,mul_zero] at h
    have ea := le_antisymm h (NNReal.coe_nonneg _)
    simp [← e,ea,r.slope_nn]
  · exact ⟨⟨div_nonneg (NNReal.coe_nonneg _) pos.le,(div_le_iff₀ pos).mpr h⟩,
      div_mul_cancel₀ _ pos.ne'⟩

theorem stage_bounded (hk : 0 < k) (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (t T : ℝ≥0) :
    Killed.BoundedMultiplier F t T r.α (r.stageMultiplier k u v) := by
  refine ⟨?_,⟨r.slope k,r.slope_nn k,?_⟩,Or.inr ⟨(k:ℝ),?_⟩⟩
  · letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h₁ : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => r.stageField k u v p.1.1 p.1.2 p.2) :=
      r.stage_pred k pu pv
    have h₂ : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := pv
    exact (NNReal.continuous_coe.measurable.comp h₁).div
      (NNReal.continuous_coe.measurable.comp h₂)
  · intro s _ w y
    have h := (r.factor (u:=u) (v:=v) hk s w y).1
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  · intro s _ w y hy
    have h : ¬ |y| ≤ (k:ℝ) := fun a => hy (abs_le.mp a)
    rw [stageMultiplier,r.stage_eq]
    simp [actual,h]

end Range
end SHEUnified.Group19.Triangle.Slab
end
