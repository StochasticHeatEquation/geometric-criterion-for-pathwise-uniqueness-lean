import Unified.DotTakeover.WeightedComparison.DF5Weighted
import DF5R7Point

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace CriticalGeometry.V8Critical
open CriticalGeometry.DF5
open Unified.Local17.Physical (FM Law powerIndex)
open SHEClosed.Actual.Regularity

universe w z v

set_option maxHeartbeats 1100000

attribute [local instance] slabTimeProb slabSpaceProb

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

/-- The positive part of the conditional average costs at most the full
absolute integral. The weight in front cancels the exact ratio in the box. -/
theorem shifted_positive_bound (L : Ω → ℝ → ℝ → ℝ) (hh : 0 < h) (k : ℝ) (t : ℝ≥0)
    (sh : Integrable (Function.uncurry (shiftedBox h L))
      (volume.prod (P.prod (slabTime.prod slabSpace))))
    (E : ℝ → Ω → ℝ)
    (ce : ∀ᵐ x, E x =ᵐ[P] P[boxAverage h k L x | F t]) :
    (∫ x, weight x * ∫ w, max (E x w) 0 ∂P) ≤
      h^(-k) * ∫ w, ∫ r, ∫ x, ‖L w r x‖ ∂volume ∂slabTime ∂P := by
  let B (x : ℝ) (w : Ω) := ∫ z, shiftedBox h L x (w,z) ∂slabTime.prod slabSpace
  have ib : Integrable (Function.uncurry B) (volume.prod P) :=
    ((measurePreserving_prodAssoc volume P (slabTime.prod slabSpace)).integrable_comp_of_integrable
      sh).integral_prod_left
  have hp := Real.rpow_nonneg hh.le (-k)
  rw [← shiftAverage (h := h) (P := P) (fun w r x => ‖L w r x‖) sh.norm,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ => le_max_right _ _)) (sh.norm.integral_prod_left.const_mul _) ?_
  filter_upwards [ce, sh.prod_right_ae, ib.prod_right_ae] with x ex hx bx
  have wx : 0 < weight x := Real.exp_pos _
  have ie : Integrable (E x) P := integrable_condExp.congr ex.symm
  have bound : (∫ w, max (E x w) 0 ∂P) ≤ ∫ w, ‖boxAverage h k L x w‖ ∂P := by
    refine (integral_mono ie.pos_part ie.norm (fun w => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    rw [integral_congr_ae (ex.mono fun _ e => congrArg (fun t : ℝ => ‖t‖) e)]
    exact integral_norm_condExp_le (m := F t) (μ := P) (boxAverage h k L x)
  refine (mul_le_mul_of_nonneg_left bound wx.le).trans ?_
  have eq : weight x * (∫ w, ‖boxAverage h k L x w‖ ∂P) =
      h^(-k) * ∫ w, ‖B x w‖ ∂P := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hx.prod_right_ae] with w hw
    have a : weight x * boxAverage h k L x w = h^(-k) * B x w := by
      unfold B
      erw [integral_prod _ hw,boxAverage]
      simp only [Function.uncurry_apply_pair,shiftedBox,integral_const_mul]
      field_simp
    simpa only [norm_mul,Real.norm_of_nonneg wx.le,Real.norm_of_nonneg hp] using
      congrArg (fun t : ℝ => ‖t‖) a
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ hp
  change (∫ w, ‖B x w‖ ∂P) ≤ ∫ z, ‖shiftedBox h L x z‖ ∂P.prod (slabTime.prod slabSpace)
  erw [integral_prod _ hx.norm]
  exact integral_mono bx.norm hx.norm.integral_prod_left (fun w => norm_integral_le_integral_norm _)

/-- A uniform bound at fixed scale, obtained solely from the two mass bounds.
No rate as h tends to zero is asserted here. -/
theorem time_majorant (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y) (hh : 0 < h) (hs : 0 < s)
    (k : ℝ) (E : ℝ → Ω → ℝ)
    (ce : ∀ᵐ x, E x =ᵐ[P] P[rawError X Y u v s h k x | F (s-400*h).toNNReal]) :
    (∫ x, weight x * ∫ w, max (E x w) 0 ∂P) ≤
      h^(-k) * ((1 + Real.exp (h/2)) * (2 * (μ : Measure ℝ).real univ)) := by
  obtain ⟨ig,bg⟩ := gapAtTime px py mx my hs
  have iG := gapOnSlab px py mx my hs hh
  have iH := slabHeatIntegrable px py hs hh ig
  let A := slabGap X Y s h + slabHeat X Y s h
  have iA : Integrable A (P.prod slabTime) := iG.add iH
  obtain ⟨L,mL,eL⟩ := errorVersion px py hs h
  have est : ∀ᵐ w ∂P, ∀ᵐ r ∂slabTime, Integrable (L w r) ∧
      (∫ z, ‖L w r z‖) ≤ A (w,r) := by
    filter_upwards [eL,errorDisintegration px py hs hh] with w ew dw
    rw [ew]
    exact dw.mono fun _ hr => ⟨hr.1,hr.2.2⟩
  have sh := shiftedIntegrable L mL A iA est h
  have c : ∀ᵐ x, E x =ᵐ[P] P[boxAverage h k L x | F (s-400*h).toNNReal] := by
    filter_upwards [ce] with x ex
    apply ex.trans
    apply condExp_congr_ae
    rw [rawEqualsBox X Y u v hh s k x]
    filter_upwards [eL] with w ew
    simp only [boxAverage,ew]
  refine (shifted_positive_bound L hh k _ sh E c).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.le _))
  have upper : (∫ w, ∫ r, ∫ x, ‖L w r x‖ ∂volume ∂slabTime ∂P) ≤
      ∫ w, ∫ r, A (w,r) ∂slabTime ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ =>
      integral_nonneg fun _ => norm_nonneg _) iA.integral_prod_left ?_
    filter_upwards [est,iA.prod_right_ae] with w hw iw
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _)
      iw (hw.mono fun _ a => a.2)
  refine upper.trans ?_
  rw [← integral_prod A iA, integral_prod_symm A iA]
  let M := 2 * (μ : Measure ℝ).real univ
  calc
    _ ≤ ∫ _r, (1 + Real.exp (h/2)) * M ∂slabTime := by
      refine integral_mono_ae iA.integral_prod_right (integrable_const _) ?_
      filter_upwards [iG.prod_left_ae,iH.prod_left_ae,
        show ∀ᵐ r ∂slabTime, r ∈ Icc (0:ℝ) 1 from ae_restrict_mem measurableSet_Icc] with r gr hr rr
      change (∫ w, slabGap X Y s h (w,r) + slabHeat X Y s h (w,r) ∂P) ≤ _
      rw [integral_add gr hr,add_mul,one_mul]
      refine add_le_add (gapAtTime px py mx my
        (add_pos_of_pos_of_nonneg hs (mul_nonneg hh.le rr.1))).2 ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left bg (Real.exp_pos (h/2)).le)
      unfold meanGap
      rw [← integral_const_mul]
      refine integral_mono hr (ig.const_mul _) fun w => ?_
      exact (heatGapBound (mul_nonneg hh.le rr.1) _ _).2.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_of_le_one_right hh.le rr.2) (by norm_num)))
          (gap_nonneg _ _))
    _ = _ := by rw [integral_const,probReal_univ,one_smul]

/-- The compact-time integrability needed for distributional comparison
follows even when the supplied asymptotic is just a real integral ratio. -/
theorem interval_integrable (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (ei : errorInput P F X Y u v k E)
    {a b : ℝ} (n : ℕ) (ha : 400 * scale n < a) :
    IntegrableOn (spatialError P E n) (Icc a b) := by
  have hh := scalePos n
  let K := scale n^(-k) * ((1 + Real.exp (scale n/2)) * (2 * (μ : Measure ℝ).real univ))
  refine (integrable_const (μ := volume.restrict (Icc a b)) K).mono'
    (positiveMeasurable ei n).1.aestronglyMeasurable ?_
  have sub : Icc a b ⊆ Ioi (400*scale n) := fun _ hs => ha.trans_le hs.1
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset sub (ei n).2] with s hs es
  have ps : 0 < s := by linarith [hs.1]
  have nn : 0 ≤ spatialError P E n s := integral_nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => le_max_right _ _)
  rw [Real.norm_of_nonneg nn]
  exact time_majorant px py mx my hh ps k (E n s) es

end CriticalGeometry.V8Critical
