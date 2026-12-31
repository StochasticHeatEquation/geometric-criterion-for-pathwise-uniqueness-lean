import Unified.ResolveSourceDom

/-! Identification of the integrated source. At almost every time the power
of the regularized probe is an integrable weight for the product of space
and probability, so that the spatial integral can be taken last. -/
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
open Shift Occup
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a j q r l : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {T : ℝ≥0}

theorem source_section (h : RandomPaths P F a ξ X u)
    (hj : 1 ≤ j) (hq : j ≤ q) (hb : UniformMoments P u q) (f k : Probe)
    (hk : ∀ x, k.f x = (f.flow r).f x ^ a) (T : ℝ≥0) :
    ∀ᵐ s ∂times T, source P X u a j f s r =
      ∫ x, k.f x * densityExpectation P X u (f.flow r) j (s,x) := by
  have hi := Source.sections h hj hq hb T k.f.continuous.measurable k.int k.pos
  filter_upwards [hi.prod_right_ae] with s hs
  let g := f.flow r
  have hm : Measurable (fun z : Ω × ℝ => g.test (X s.toNNReal z.1)) :=
    g.measurable.comp (((h.adapted _).mono (F.le _) le_rfl).comp measurable_fst)
  have ht : Integrable (fun z : Ω × ℝ =>
      g.test (X s.toNNReal z.1) * (k.f z.2 * (u s.toNNReal z.1 z.2 : ℝ)^j)) (P.prod volume) :=
    hs.bdd_mul (c:=1) hm.aestronglyMeasurable (ae_of_all _ fun z => g.norm_bound _)
  refine Eq.trans ?_ ((integral_prod _ ht).symm.trans ((integral_prod_symm _ ht).trans ?_))
  · refine integral_congr_ae ?_
    filter_upwards with ω
    simp only [price,add_sub_cancel_left,hk,g,integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [densityExpectation,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with ω
  exact mul_left_comm _ _ _

theorem source_rate (h : RandomPaths P F a ξ X u) (hf : Fixed X P)
    (hj : 1 ≤ j) (hq : j ≤ q) (hb : UniformMoments P u q) (f k : Probe)
    (hk : ∀ x, k.f x = (f.flow r).f x ^ a) (hT : 0 < T) (hl : 0 ≤ l) :
    (∫ s in Ioc (0:ℝ) (T:ℝ), exp (-l*s)*source P X u a j f s r) =
      rate (occupation P X T l) (f.flow r) k j := by
  obtain ⟨C,hC,hb'⟩ := hb T hT
  obtain ⟨hi,he⟩ := occupation_rate h hf hl hj hq hC hb' (f.flow r) k
  have ht : Integrable (fun z : ℝ × ℝ =>
      exp (-l*z.1) * (k.f z.2 * densityExpectation P X u (f.flow r) j z))
      (Clock.spaceTime T) := by
    refine hi.bdd_mul (c:=1) (by fun_prop) ?_
    rw [Clock.spaceTime]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hp.1.le)
  refine Eq.trans ?_ ((integral_prod _ ht).symm.trans he)
  refine integral_congr_ae ?_
  filter_upwards [source_section h hj hq hb f k hk T] with s hs
  rw [hs,integral_const_mul]

end Unified.Resolve
