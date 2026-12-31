import Unified.DotTakeover.G04Symbol
open Real Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace G04.Dual
namespace Flow
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] [NullSingletonClass ρ]
  {a b c m : ℝ}

/-- Time elapsed under the physical clock during one absorbing segment. -/
def elapsed (ρ : Measure ℝ) (a s : ℝ) := ∫ _ in a..s, (1:ℝ) ∂ρ

omit [IsFiniteMeasure ρ] [NullSingletonClass ρ] in
theorem elapsed_eq (h : a ≤ b) : elapsed ρ a b = ρ.real (Ioc a b) := by
  rw [elapsed, intervalIntegral.integral_of_le h, setIntegral_const, smul_eq_mul, mul_one]

theorem elapsed_cont (ρ : Measure ℝ) [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    (a : ℝ) : Continuous (elapsed ρ a) :=
  (integrable_const (μ:=ρ) (1:ℝ)).continuous_primitive a

omit [NullSingletonClass ρ] in
theorem elapsed_mono {x y : ℝ} (h : a ≤ x) (h' : x ≤ y) :
    elapsed ρ a x ≤ elapsed ρ a y := by
  rw [elapsed_eq h, elapsed_eq (h.trans h')]
  exact measureReal_mono (Ioc_subset_Ioc_right h')

/-- Flat portions of the clock are permitted. No inverse density is used. -/
theorem elapsed_map (h : a ≤ b) :
    (ρ.restrict (Ioc a b)).map (elapsed ρ a) =
    volume.restrict (Ioc 0 (ρ.real (Ioc a b))) := by
  have hc := elapsed_cont ρ a
  have ha : elapsed ρ a a = 0 := by simp [elapsed]
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply hc.measurable measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hc.measurable),
    Measure.restrict_apply measurableSet_Iic, inter_comm (Iic u), Ioc_inter_Iic, Real.volume_Ioc, sub_zero, ← elapsed_eq h]
  by_cases hu : u < 0
  · have H : (elapsed ρ a ⁻¹' Iic u) ∩ Ioc a b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro s ⟨hs,ht⟩
      exact hu.not_ge (ha ▸ elapsed_mono (ρ:=ρ) le_rfl ht.1.le |>.trans hs)
    rw [H, measure_empty, ENNReal.ofReal_of_nonpos (le_trans inf_le_right hu.le)]
  have hu' := le_of_not_gt hu
  have hm : elapsed ρ a a ≤ elapsed ρ a b := elapsed_mono le_rfl h
  have hc' : IsCompact (Icc a b ∩ {s | elapsed ρ a s ≤ u}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨x,hx⟩ := hc'.exists_isGreatest ⟨a,⟨le_rfl,h⟩,ha.le.trans hu'⟩
  have he : (elapsed ρ a ⁻¹' Iic u) ∩ Ioc a b = Ioc a x := by
    ext s
    constructor
    · rintro ⟨hs,hst⟩
      exact ⟨hst.1,hx.2 ⟨Ioc_subset_Icc_self hst,hs⟩⟩
    · intro hs
      exact ⟨(elapsed_mono hs.1.le hs.2).trans hx.1.2,hs.1,hs.2.trans hx.1.1.2⟩
  have ex : elapsed ρ a x = elapsed ρ a b ⊓ u := by
    refine le_antisymm (le_inf (elapsed_mono hx.1.1.1 hx.1.1.2) hx.1.2) ?_
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc h hc.continuousOn
      (show elapsed ρ a b ⊓ u ∈ Icc (elapsed ρ a a) (elapsed ρ a b) from
        ⟨le_inf hm (ha.le.trans hu'),inf_le_left⟩)
    rw [← ey]
    exact elapsed_mono hy.1 (hx.2 ⟨hy,ey.le.trans inf_le_right⟩)
  rw [he, ← ex,elapsed_eq hx.1.1.1,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem piece (h : a ≤ b) (c m : ℝ) {p : ℝ → ℝ}
    (hp : ∀ s ∈ Ioc a b, p s = m - c * ρ.real (Ioc a s)) :
    exp (-(m - c * ρ.real (Ioc a b))) =
      exp (-m) + c * ∫ s in Ioc a b, exp (-p s) ∂ρ := by
  let f (r : ℝ) := exp (-(m - c * r))
  have hc : Continuous f := by unfold f; fun_prop
  have eq : (∫ s in Ioc a b, exp (-p s) ∂ρ) =
      ∫ r in 0..ρ.real (Ioc a b), f r := by
    rw [intervalIntegral.integral_of_le measureReal_nonneg, ← elapsed_map h,
      integral_map (elapsed_cont ρ a).measurable.aemeasurable hc.aestronglyMeasurable]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      simp only [f, hp s hs,elapsed_eq hs.1.le]
  have hd (r : ℝ) (_ : r ∈ uIcc 0 (ρ.real (Ioc a b))) : HasDerivAt f (c * f r) r := by
    convert ((((hasDerivAt_id' r).const_mul c).const_sub m).neg.exp) using 1
    simp [f,mul_comm]
  rw [eq, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul hc).intervalIntegrable _ _)]
  simp [f]
end Flow
end G04.Dual
#print axioms G04.Dual.Flow.piece
