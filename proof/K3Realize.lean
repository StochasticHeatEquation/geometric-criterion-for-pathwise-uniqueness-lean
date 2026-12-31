import K3Complete
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory10 Group13.Band
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {a : Index} {F : Filtration ℝ≥0 m}


def trunc (a : Index) (n : ℕ) (g : Point → ℝ) :=
  (exhaustion a n).carrier.indicator (fun p => clipMark n (g p))

def err (B : Window a) (g : Point → ℝ) (n : ℕ) :=
  ∫ p in B.carrier, ‖trunc a n g p - g p‖ ∂intensity a

theorem trunc_bound (g : Point → ℝ) (n : ℕ) (p : Point) : ‖trunc a n g p‖ ≤ ‖g p‖ := by
    by_cases h : p ∈ (exhaustion a n).carrier
    · unfold trunc
      rw [indicator_of_mem h,Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
      have hn := Nat.cast_nonneg (α:=ℝ) n
      exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (g p)]) (neg_abs_le _)),
        max_le (by linarith [abs_nonneg (g p)]) ((min_le_right _ _).trans (le_abs_self _))⟩
    · unfold trunc
      rw [indicator_of_notMem h,norm_zero]
      exact norm_nonneg _

theorem trunc_meas {g : Point → ℝ} (mg : Measurable g) (n : ℕ) : Measurable (trunc a n g) := by
  have mc : Measurable (fun p => clipMark n (g p)) := by unfold clipMark; fun_prop
  exact mc.indicator (exhaustion a n).measurable

theorem err_limit (B : Window a) {g : Point → ℝ} (mg : Measurable g)
    (ig : IntegrableOn g B.carrier (intensity a)) :
    Tendsto (err B g) atTop (𝓝 0) := by
  have ht (p : Point) : Tendsto (fun n => trunc a n g p) atTop (𝓝 (g p)) := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ k, spanningSets (intensity a) k by
      rw [iUnion_spanningSets]; exact mem_univ _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop |g p|)] with n hn hn'
    have h : p ∈ (exhaustion a n).carrier := monotone_spanningSets _ hn hk
    unfold trunc
    rw [indicator_of_mem h,clipMark,min_eq_right (abs_le.mp hn').2,max_eq_right (abs_le.mp hn').1]


  unfold err
  rw [← integral_zero Point ℝ (μ:=(intensity a).restrict B.carrier)]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖g p‖ + ‖g p‖)
    (fun n => ((trunc_meas mg n).sub mg).norm.aestronglyMeasurable) (ig.norm.add ig.norm)
    (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans (add_le_add_left (trunc_bound g n p) _)
  · simpa only [sub_self,norm_zero] using ((ht p).sub_const (g p)).norm

theorem err_bound (B : Window a) {g : Point → ℝ} (mg : Measurable g)
    (ig : IntegrableOn g B.carrier (intensity a)) (n : ℕ) (t : ℝ≥0) :
    |partialDebt B g n t - debt B g t| ≤ err B g n := by
  have it : IntegrableOn (trunc a n g) B.carrier (intensity a) :=
    Integrable.mono ig (trunc_meas mg n).aestronglyMeasurable (ae_of_all _ (trunc_bound g n))
  let S := {p : Point | p.1 ≤ t}
  have eq : partialDebt B g n t =
      ∫ p in S, trunc a n g p ∂(intensity a).restrict B.carrier := by
    rw [trunc, integral_indicator (exhaustion a n).measurable,
      Measure.restrict_restrict (exhaustion a n).measurable]
    rfl
  rw [eq,debt,← integral_sub it.integrableOn ig.integrableOn,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (it.sub ig).norm (ae_of_all _ fun _ => norm_nonneg _))

theorem realize (D : MarkedPRM a P F) (B : Window a)
    [IsProbabilityMeasure (P[|absent D B])]
    {g : Ω × Point → ℝ} (mg : Measurable g)
    (ig : ∀ᵐ ω ∂P, IntegrableOn (fun p => g (ω,p)) B.carrier (intensity a))
    {I : ℝ≥0 → Ω → ℝ} (hi : IsIntegral D (fun ω p => g (ω,p)) I) :
    (driver D B).Integral g (fun t ω => I t ω + debt B (fun p => g (ω,p)) t) := by
  intro T ε he
  let A := absent D B
  let e := fun n ω => err B (fun p => g (ω,p)) n
  have me (n : ℕ) : AEStronglyMeasurable (e n) P := by
    have mc : Measurable (fun z => clipMark n (g z)) := by unfold clipMark; fun_prop
    have mm : Measurable (fun z : Ω × Point => trunc a n (fun p => g (z.1,p)) z.2) :=
      mc.indicator (measurable_snd (exhaustion a n).measurable)
    exact (mm.sub mg).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have m (ω : Ω) : Measurable (fun p => g (ω,p)) := mg.comp measurable_prodMk_left
  have he' := half_pos he
  have hd := tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_of_tendsto_ae (g:=fun _ => 0) me
      (ig.mono fun w hw => err_limit B (m w) hw)) _ he'
  simp only [sub_zero,Real.norm_eq_abs] at hd
  have hl := hd.add (hi T _ he')
  have hs := ENNReal.Tendsto.const_mul (a:=(P A)⁻¹) hl
    (Or.inr (ENNReal.inv_ne_top.mpr (absent_pos D B).ne'))
  rw [add_zero,mul_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => bot_le) (fun n => ?_)
  rw [cond_apply (absent_meas D B)]
  apply mul_le_mul_right
  refine (measure_mono_ae ?_).trans (measure_union_le ..)
  filter_upwards [ig] with w hw
  rintro ⟨ha,t,ht,hbad⟩
  by_cases h : ε / 2 ≤ |e n w|
  · exact Or.inl h
  refine Or.inr ⟨t,ht,?_⟩
  have ex := primitive_split D B (driver D B) rfl m (fun _ _ _ => rfl) ha n t
  have eb := (err_bound B (m w) hw n t).trans_lt ((le_abs_self _).trans_lt (not_le.mp h))
  rw [ex]
  rcases lt_abs.mp hbad with h1|h1
  · exact lt_abs.mpr (Or.inl (by linarith [(abs_lt.mp eb).2]))
  · exact lt_abs.mpr (Or.inr (by linarith [(abs_lt.mp eb).1]))

#print axioms realize
#print axioms err_limit
#print axioms err_bound
end SHEUnified.K3.Cut