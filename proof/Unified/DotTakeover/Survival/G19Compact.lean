import Unified.DotTakeover.Survival.G19Interval

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Local17.Physical Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

variable {R k t C M : ℝ}

theorem heat_four (ht : 0 < t) (hu : t ≤ 1) {x : ℝ} (hx : |x| ≤ M) (y : ℝ) :
    heatKernel t (y-x) ≤ ((Real.sqrt t)⁻¹ * (Real.sqrt 4 * Real.exp (M^2 / 2))) *
      heatKernel 4 y := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Local18.envelope_four hx y) (by positivity))
  rw [heatKernel, if_pos ht, heatKernel, if_pos zero_lt_one,
    Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity) t, mul_inv_rev, mul_one, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (sq_nonneg (y-x)) (sub_nonneg.mpr hu)]

def compactFactor (t M : ℝ) :=
  (2*M) * ((Real.sqrt t)⁻¹ * (Real.sqrt 4 * Real.exp (M^2 / 2)))

theorem compact_charge (μ : FM) (ht : 0 < t) (hu : t ≤ 1) (hm : 0 < M)
    {A : Set ℝ} (h : A ⊆ Icc (-M) M) :
    gapPair μ t A ≤ compactFactor t M * Local18.moment μ 4 := by
  rw [gapPair, Local18.moment, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ (fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _))
    ((Local18.kernel_integrable μ (by norm_num : (0:ℝ) < 4)).const_mul _) ?_
  filter_upwards with y
  let c := ((Real.sqrt t)⁻¹ * (Real.sqrt 4 * Real.exp (M^2 / 2))) * heatKernel 4 y
  calc
    _ ≤ ∫ x in Icc (-M) M, heatKernel t (y-x) :=
      setIntegral_mono_set (integrable_heatKernel_sub ht y).integrableOn
        (ae_of_all _ fun _ => heatKernel_nonneg _ _) (Eventually.of_forall fun _ hx => h hx)
    _ ≤ ∫ _ in Icc (-M) M, c := setIntegral_mono_on
      (integrable_heatKernel_sub ht y).integrableOn (integrable_const c) measurableSet_Icc
      (fun _ hx => heat_four ht hu (abs_le.mpr hx) y)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
        show M - -M = 2*M by ring, compactFactor, mul_assoc]
      dsimp only [c]
      ring

def compactCost (k C R t L : ℝ) :=
  (gapCount (-(|L|+1)) (|L|+1) t : ℝ) *
    (C * t^(-(k+1/2)) * compactFactor t (|L|+1+4*R*Real.sqrt t))

theorem compact_of_short {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : FM} {X : Paths.Process Ω}
    (h : shortBound P X μ k C R) (hc : 0 < C) (hr : 4 ≤ R)
    (ht : 0 < t) (hu : t ≤ 1) (L : ℝ) :
    P.real {w | 0 < (X t.toNNReal w).toMeasure (Icc (-L) L)} ≤
      compactCost k C R t L * Local18.moment μ 4 := by
  let U := |L|+1
  let M := U+4*R*Real.sqrt t
  have hr' : 0 < R := by linarith
  have hp : 0 < U := by unfold U; positivity
  have hm : 0 < M := by unfold M; positivity
  have lu : -U < U := by linarith
  have grid := gap_cover ht lu
  let E := fun j => {w | 0 < (X t.toNNReal w).toMeasure (gapCell (-U) U t j)}
  have sub : {w | 0 < (X t.toNNReal w).toMeasure (Icc (-L) L)} ⊆ ⋃ j, E j := by
    intro w hw
    have base : Icc (-L) L ⊆ Ioo (-U) U := by
      rintro x ⟨hl,hu'⟩
      unfold U
      constructor <;> linarith [le_abs_self L]
    have hs : 0 < (X t.toNNReal w).toMeasure (⋃ j, gapCell (-U) U t j) :=
      lt_of_lt_of_le hw (measure_mono (base.trans grid.1))
    exact mem_iUnion.mpr (exists_measure_pos_of_not_measure_iUnion_null hs.ne')
  let A := C*t^(-(k+1/2))
  have cell (j : Fin (gapCount (-U) U t)) :
      P.real (E j) ≤ A * compactFactor t M * Local18.moment μ 4 := by
    obtain ⟨s,b,e,_,hw⟩ := (grid.2 j).2
    have width : shortWidth (gapCell (-U) U t j) t := by
      rw [e]
      rintro x ⟨hx,_⟩ y ⟨_,hy⟩
      linarith
    have inside : gapWindow (-U) U R t j ⊆ Icc (-M) M := by
      intro y hy
      obtain ⟨z,hz,hd⟩ := gap_enlarged_cell ht lu R j y hy
      rw [closure_Ioo lu.ne] at hz
      obtain ⟨l,u⟩ := hz
      obtain ⟨d,d'⟩ := abs_le.mp hd
      unfold M
      constructor <;> linarith
    rw [mul_assoc A]
    exact (h t ht (gapCell (-U) U t j) (by rw [e]; exact ordConnected_Icc) width).trans
      (mul_le_mul_of_nonneg_left (compact_charge μ ht hu hm inside) (by positivity))
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun j _ => cell j)).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rfl

end SHEUnified.Group19
end

#check @SHEUnified.Group19.heat_four
#print axioms SHEUnified.Group19.heat_four
#check @SHEUnified.Group19.compactFactor
#print axioms SHEUnified.Group19.compactFactor
#check @SHEUnified.Group19.compact_charge
#print axioms SHEUnified.Group19.compact_charge
#check @SHEUnified.Group19.compactCost
#print axioms SHEUnified.Group19.compactCost
#check @SHEUnified.Group19.compact_of_short
#print axioms SHEUnified.Group19.compact_of_short
#check @Unified.Local18.envelope_four
#print axioms Unified.Local18.envelope_four
#check @Unified.Theory03.Forward.gap_cover
#print axioms Unified.Theory03.Forward.gap_cover
#check @Unified.Theory03.Forward.gap_enlarged_cell
#print axioms Unified.Theory03.Forward.gap_enlarged_cell
