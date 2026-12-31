import DotL11ReverseFTC

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a b C s v A : ℝ} {p z g : ℝ → Ω → ℝ}
  {M : ℝ≥0 → Ω → ℝ}
set_option maxHeartbeats 1600000

def clock (b v : ℝ) := (b-v).toNNReal

def primitive (b : ℝ) (p : ℝ → Ω → ℝ) (s : ℝ) (ω : Ω) :=
  ∫ v in Ioc s b, p v ω

def slope (b : ℝ) (p : ℝ → Ω → ℝ) (v : ℝ) (ω : Ω) :=
  Real.exp (primitive b p v ω) * p v ω

structure Rate (F : Filtration ℝ≥0 m) (a b C : ℝ) (p : ℝ → Ω → ℝ) : Prop where
  nonneg : 0 ≤ C
  meas : Measurable (Function.uncurry p)
  past : ∀ s ∈ Icc a b, Measurable[F (clock b s)] (p s)
  accrued : ∀ s ∈ Icc a b, Measurable[F (clock b s)] (primitive b p s)
  full : ∀ ω, IntegrableOn (fun v => p v ω) (Ioc a b)
  cost : ∀ ω, ∫ v in Ioc a b, |p v ω| ≤ C

theorem Rate.bound (h : Rate F a b C p) (hs : s ∈ Icc a b) (ω : Ω) :
    |primitive b p s ω| ≤ C := by
  rw [primitive,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact (setIntegral_mono_set (h.full ω).abs (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ ht => Ioc_subset_Ioc_left hs.1 ht)).trans (h.cost ω)

theorem Rate.meas_primitive (h : Rate F a b C p) :
    Measurable (Function.uncurry (primitive b p)) := by
  let J : Set ((ℝ × Ω) × ℝ) := {q | q.1.1 < q.2 ∧ q.2 ≤ b}
  have mj : MeasurableSet J := (measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  let f := fun q : (ℝ × Ω) × ℝ => p q.2 q.1.2
  have mf : Measurable f := h.meas.comp (measurable_snd.prodMk measurable_fst.snd)
  have he : Function.uncurry (primitive b p) = fun q => ∫ v, J.indicator f (q,v) := by
    funext q
    change (∫ v in Ioc q.1 b, p v q.2) = _
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact ((mf.indicator mj).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem Rate.aux_int (h : Rate F a b C p) (hs : s ∈ Icc a b)
    {Y : Ω → ℝ} (hy : Integrable Y P) :
    Integrable (fun q : ℝ × Ω => slope b p q.1 q.2 * Y q.2)
      (((volume : Measure ℝ).restrict (Ioc s b)).prod P) := by
  have hm : Measurable (Function.uncurry (slope b p)) := h.meas_primitive.exp.mul h.meas
  have hs' : Ioc s b ⊆ Ioc a b := Ioc_subset_Ioc_left hs.1
  have hi (ω) : IntegrableOn (fun v => |p v ω| * (Real.exp C * ‖Y ω‖)) (Ioc s b) :=
    ((h.full ω).mono_set hs').abs.mul_const _
  have hb (ω) : ∀ᵐ v ∂(volume : Measure ℝ).restrict (Ioc s b),
      ‖slope b p v ω * Y ω‖ ≤ |p v ω| * (Real.exp C * ‖Y ω‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv' : v ∈ Icc a b := ⟨hs.1.trans hv.1.le,hv.2⟩
    have he := Real.exp_le_exp.mpr (le_trans (le_abs_self _) (h.bound hv' ω))
    rw [slope,norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs]
    calc
      _ ≤ Real.exp C * |p v ω| * ‖Y ω‖ := by gcongr
      _ = _ := by ring
  have ma : AEStronglyMeasurable (fun q : ℝ × Ω => slope b p q.1 q.2 * Y q.2)
      (((volume : Measure ℝ).restrict (Ioc s b)).prod P) :=
    hm.aestronglyMeasurable.mul hy.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' ma).mpr ⟨?_,?_⟩
  · filter_upwards [ma.prodMk_right] with ω hw
    exact (hi ω).mono' hw (hb ω)
  refine (hy.norm.const_mul (C * Real.exp C)).mono'
    ma.prod_swap.norm.integral_prod_right' ?_
  filter_upwards [ma.prodMk_right] with ω hw
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_mono_ae ((hi ω).mono' hw (hb ω)).norm (hi ω) (hb ω)).trans ?_
  rw [integral_mul_const,mul_assoc C]
  exact mul_le_mul_of_nonneg_right
    ((setIntegral_mono_set (h.full ω).abs (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ fun _ ht => hs' ht)).trans (h.cost ω))
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
end
