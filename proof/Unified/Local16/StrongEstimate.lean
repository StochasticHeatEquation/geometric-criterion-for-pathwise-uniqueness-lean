import Unified.Local16.StrongCoefficient

/- On each fixed horizon the short time factor stays uniform at every step.
The previous equality is used only in product measure on the preceding strip. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

variable {B h : ℝ≥0} {ω : Ω} {b : Fixed a}

omit m in
theorem on_box (b : Fixed a) (ha : 0 < a) (hTB : T ≤ B) (γ : ℝ)
    (u v : Paths.Field Ω) (ω : Ω) :
    (∫⁻ z : ℝ × ℝ, ‖b.diff γ T u v z.1.toNNReal ω z.2‖ₑ ^ a ∂Clock.spaceTime T) =
    ∫⁻ z : ℝ × ℝ, ‖b.diff γ T u v z.1.toNNReal ω z.2‖ₑ ^ a
      ∂(Clock.spaceTime T).restrict (b.box B) := by
  have hs : MeasurableSet (b.box B) := measurableSet_Ioc.prod b.interval.measurableSet
  rw [← lintegral_indicator hs]
  apply lintegral_congr_ae
  rw [Conv.spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with z hz
  have hz0 : z.1 ∈ Ioc (0:ℝ) (T:ℝ) := hz
  by_cases hy : z.2 ∈ b.A
  · have hz' : z ∈ b.box B := ⟨⟨hz0.1,hz0.2.trans (NNReal.coe_le_coe.mpr hTB)⟩,hy⟩
    rw [indicator_of_mem hz']
  · have hz' : z ∉ b.box B := fun e => hy e.2
    rw [indicator_of_notMem hz']
    simp [Fixed.diff,Conv.integrand,amplitude,Fixed.scheme,hy,ENNReal.zero_rpow_of_pos ha]

omit m in
theorem norm_on_box (b : Fixed a) (ha : 0 < a) (ha' : a ≤ 2)
    {f : ℝ × ℝ → Conv.Space} {g : ℝ × ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ᵐ z ∂Clock.spaceTime T, ‖f z‖ ≤ C * ‖g z‖) (B : ℝ≥0) :
    (∫⁻ z, ‖f z‖ₑ ^ a ∂(Clock.spaceTime T).restrict (b.box B)) ^ (1/a:ℝ) ≤
      ENNReal.ofReal C * b.cost B * eLpNorm g 2 (Clock.spaceTime T) := by
  let ν := (Clock.spaceTime T).restrict (b.box B)
  have fm : AEStronglyMeasurable f ν := hf.aestronglyMeasurable
  have sq : eLpNorm' f 2 ν ≤ ENNReal.ofReal C * eLpNorm g 2 (Clock.spaceTime T) := by
    have htwo : eLpNorm f 2 ν = eLpNorm' f 2 ν := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) fm,ENNReal.toReal_ofNat]
    rw [← htwo]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul fm (ae_restrict_of_ae hb) 2).trans
      (mul_le_mul_right (eLpNorm_mono_measure g Measure.restrict_le_self) _)
  have hx : ν univ ^ (1/a-1/2 : ℝ) ≤ b.cost B := by
    apply ENNReal.rpow_le_rpow _ (sub_nonneg.mpr (one_div_le_one_div_of_le ha ha'))
    rw [show ν univ = Clock.spaceTime T (b.box B) from Measure.restrict_apply_univ _,
      Conv.spaceTime_eq]
    exact Measure.restrict_le_self _
  have hroot := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ ha ha' fm
  rw [eLpNorm'_eq_lintegral_eNorm] at hroot
  refine hroot.trans ((mul_le_mul_left sq _).trans ((mul_le_mul_right hx _).trans_eq ?_))
  ac_rfl

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem clock_gap (b : Fixed a) (ha : 0 < a) (ha' : a ≤ 2)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hTB : T ≤ B) (hl : T ≤ R+h)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (he : Same R u v ω) :
    Tail.clock a 0 T (b.diff γ T u v) ω ^ (1/a:ℝ) ≤ b.coeff γ B h * gap u v T ω := by
  have p := diff_pred b γ T hu hv
  have heq := Tail.prod_clock p a 0 T ω
  rw [NNReal.coe_zero] at heq
  rw [heq]
  change (∫⁻ z : ℝ × ℝ, ‖b.diff γ T u v z.1.toNNReal ω z.2‖ₑ ^ a ∂Clock.spaceTime T) ^
    (1/a:ℝ) ≤ _
  rw [on_box b ha hTB]
  have m1 : Measurable (fun z : ℝ × ℝ => b.diff γ T u v z.1.toNNReal ω z.2) :=
    p.meas.comp (f := fun z : ℝ × ℝ => (ω,z)) (measurable_const.prodMk measurable_id)
  exact norm_on_box b ha ha' (f:=fun z => b.diff γ T u v z.1.toNNReal ω z.2)
    (g:=realField u ω - realField v ω) (C:=b.lip γ * radius h)
    (T:=T) m1 (diff_bound b hg hg' hl he) B

omit m in
theorem gap_rep {M N : ℝ≥0 → Ω → Conv.Space}
    (hm : Conv.Represents T μ u M ω) (hn : Conv.Represents T μ v N ω) :
    ‖(M-N) T ω‖ₑ = gap u v T ω := by
  have he : (⇑((M-N) T ω)) =ᵐ[volume] Conv.field T u ω - Conv.field T v ω := by
    have eq : (M-N) T ω =
        (Conv.init T μ + M T ω : Conv.Space) - (Conv.init T μ + N T ω) := by
      simp
    rw [eq]
    exact (Lp.coeFn_sub _ _).trans (hm.2.1.symm.sub hn.2.1.symm)
  rw [Lp.eNorm_def,eLpNorm_congr_ae he,gap,Conv.spaceTime_eq]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_Ioc.preimage measurable_fst).nullMeasurableSet]
  congr 1
  funext z
  simp only [Conv.field,realField,Pi.sub_apply,Set.indicator]
  split_ifs <;> simp

theorem path_equation (x : SchemePath d c γ μ X u) :
    d.Equation c γ μ X u ∧ Paths.WeakData P F a μ X u ∧ (1/a ≤ γ ∧ γ < 1) := by
  cases d with
  | white W => exact ⟨⟨x.data,x.equation⟩,x.data,x.range⟩
  | marked D => exact ⟨⟨x.data,x.equation⟩,x.data,x.range⟩

theorem gap_finite (x : SchemePath d c γ μ X u) (y : SchemePath d c γ μ Y v) (T : ℝ≥0) :
    (∫⁻ ω, gap u v T ω ∂P) ≠ ∞ := by
  have hx := (regularized_bounds x (le_refl μ.mass)).1.energy
  have hy := (regularized_bounds y (le_refl μ.mass)).1.energy
  have h1 := (ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (hx.finite T) (hx.bound T))).1
  have h2 := (ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (hy.finite T) (hy.bound T))).1
  have h3 : Measurable (RegularizedBounds.physicalNorm u T) := by
    unfold RegularizedBounds.physicalNorm
    have hu := (path_equation x).2.1.predictable
    simp_rw [← RegularizedBounds.window,norm_two hu]
    exact ((accrued_past hu 2 T).mono (F.le T) le_rfl).pow_const (1/(2:ℝ))
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1,h2⟩)
  rw [← lintegral_add_left h3]
  apply lintegral_mono
  intro ω
  rw [gap,RegularizedBounds.window]
  exact eLpNorm_sub_le (by norm_num)

theorem gap_bound (x : SchemePath d b.scheme γ μ X u) (y : SchemePath d b.scheme γ μ Y v)
    (ha : 0 < a) (ha' : a ≤ 2) (hTB : T ≤ B) (hl : T ≤ R+h)
    (he : ∀ᵐ ω ∂P, Same R u v ω) :
    (∫⁻ ω, gap u v T ω ∂P) ≤ factor a * b.coeff γ B h * (∫⁻ ω, gap u v T ω ∂P) := by
  obtain ⟨qx,_,lo,hi⟩ := path_equation x
  obtain ⟨hu,_,M,j,jr⟩ := original qx T
  obtain ⟨hv,_,N,k,kr⟩ := original (path_equation y).1 T
  have hp := diff_pred b γ T hu hv
  have gx : ∀ᵐ ω ∂P, ‖(M-N) T ω‖ₑ = gap u v T ω := by
    filter_upwards [jr,kr] with ω h1 h2 using gap_rep h1 h2
  have gc : ∀ᵐ ω ∂P, Tail.clock a 0 T (b.diff γ T u v) ω ^ (1/a:ℝ) ≤
      b.coeff γ B h * gap u v T ω := by
    filter_upwards [he] with ω hw using
      clock_gap b ha ha' ((by positivity : 0 < 1/a).le.trans lo) hi.le hTB hl hu hv hw
  have gf : ∀ᵐ ω ∂P, Tail.clock a 0 T (b.diff γ T u v) ω ≠ ∞ := by
    filter_upwards [gx,gc] with ω hx hw
    intro hh
    rw [hh,ENNReal.top_rpow_of_pos (by positivity),← hx] at hw
    exact ENNReal.mul_ne_top (coeff_fin b ha ha' γ B h) (eNorm_ne_top (x:=(M-N) T ω))
      (top_le_iff.mp hw)
  refine (lintegral_congr_ae gx).symm.le.trans
    ((first_moment hp (integral_sub j k hp gf)).trans ?_)
  rw [mul_assoc,← lintegral_const_mul' _ _ (coeff_fin b ha ha' γ B h)]
  exact mul_le_mul_right (lintegral_mono_ae gc) _

end Unified.Local16.Strong
