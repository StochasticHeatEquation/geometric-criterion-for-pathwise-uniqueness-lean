import Unified.ResolvePoissonSlab

/-! Quadratic slab errors vanish on bisecting accumulated intensity. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable.Laplace

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)

theorem mean_err (A : Window a) (M : ℝ) :
    let d := (intensity a).real A.carrier
    let e := fun ω => err M d (D.count A ω)
    Integrable e P ∧ (∫ ω, e ω ∂P) = Real.exp M * (2 + Real.exp M) * d^2 := by
  obtain ⟨h,h1,h2⟩ := D.count_moments A
  have hi := h.integrable (by norm_num)
  have hj := h.integrable_sq
  let d := (intensity a).real A.carrier
  have hk := (hj.sub hi).add (integrable_const (μ := P) (Real.exp M * d^2))
  refine ⟨(hk.add (hi.mul_const d)).const_mul _,?_⟩
  dsimp only [err]
  erw [integral_const_mul,integral_add hk (hi.mul_const d),
    integral_add (hj.sub hi) (integrable_const _),integral_sub hj hi,integral_const,
    integral_mul_const,h2,h1,probReal_univ,one_smul]
  ring

theorem bisect {L f : ℝ≥0 → ℝ} (hc : Continuous L) (hm : Monotone L)
    {s t : ℝ≥0} (hst : s ≤ t) (C : ℝ)
    (h : ∀ x y, s ≤ x → x ≤ y → |f y - f x| ≤ C * (L y - L x)^2) : f t = f s := by
  have hi (n : ℕ) (x y : ℝ≥0) (hx : s ≤ x) (hy : x ≤ y) :
      |f y - f x| ≤ (1/2 : ℝ)^n * (C * (L y - L x)^2) := by
    induction n generalizing x y with
    | zero => simpa using h x y hx hy
    | succ n ih =>
      have hxy := hm hy
      obtain ⟨z,⟨hz,hz'⟩,he⟩ := intermediate_value_Icc hy hc.continuousOn
        (show (L x + L y)/2 ∈ Icc (L x) (L y) from ⟨by linarith,by linarith⟩)
      refine (abs_sub_le _ (f z) _).trans ((add_le_add (ih z y (hx.trans hz) hz')
        (ih x z hx hz)).trans ?_)
      rw [he,pow_succ]
      exact le_of_eq (by ring)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (C * (L t - L s)^2)
  rw [zero_mul] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto ht (Eventually.of_forall (fun n => hi n s t le_rfl hst))))

def mass (A : Window a) (t : ℝ≥0) := (clockMass a A.carrier t).toReal

theorem mass_fin (A : Window a) (t : ℝ≥0) : clockMass a A.carrier t ≠ ∞ :=
  ne_top_of_le_ne_top A.finite (measure_mono inter_subset_right)

theorem mass_diff (A : Window a) {s t : ℝ≥0} (hst : s ≤ t) :
    (intensity a).real (slab A s t).carrier = mass A t - mass A s := by
  have he : (slab A s t).carrier = (before t ∩ A.carrier) \ (before s ∩ A.carrier) := by
    change A.carrier ∩ (before t \ before s) = _
    grind
  rw [he,measureReal_sdiff (s₁ := before t ∩ A.carrier) (s₂ := before s ∩ A.carrier) (fun p hp => ⟨le_trans hp.1 hst,hp.2⟩)
    ((before_meas s).inter A.measurable) (mass_fin A t)]
  rfl

variable [F.IsComplete P]
omit [F.IsComplete P] in
theorem value_int (h : SimpleWindow a F g) (t : ℝ≥0) : Integrable (D.value g t) P :=
  ((D.process_martingale h.pred h.square).integrable t).congr (D.value_ae h t).symm

theorem density_meas (h : SimpleWindow a F g) (t : ℝ≥0) :
    Measurable[F t] (density a g (D.value g) t) :=
  (((D.value_adapted h t).neg.sub (area_adapted h.pred a t))).exp

theorem density_int (h : SimpleWindow a F g) (hn : ∀ z, 0 ≤ g z) (t : ℝ≥0) :
    Integrable (density a g (D.value g) t) P := by
  obtain ⟨A,hA⟩ := h.support
  exact Integrable.of_bound ((density_meas D h t).mono (F.le t) le_rfl).aestronglyMeasurable _
    (ae_of_all _ (density_bound D h hn hA t))

omit [F.IsComplete P] in
theorem cancel (h : SimpleWindow a F g) {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set Ω} (hB : MeasurableSet[F s] B)
    {Z : Ω → ℝ} (hm : Measurable[F s] Z) {C : ℝ} (hb : ∀ ω, ‖Z ω‖ ≤ C) :
    Integrable (fun ω => Z ω * (D.value g t ω - D.value g s ω)) P ∧
    (∫ ω in B, Z ω * (D.value g t ω - D.value g s ω) ∂P) = 0 := by
  have hi (r : ℝ≥0) : Integrable (Z * D.value g r) P :=
    (value_int D h r).bdd_mul (hm.mono (F.le s) le_rfl).aestronglyMeasurable (ae_of_all _ hb)
  have he : P[D.value g t | F s] =ᵐ[P] D.value g s :=
    (condExp_congr_ae (D.value_ae h t)).trans
      (((D.process_martingale h.pred h.square).condExp_ae_eq hst).trans (D.value_ae h s).symm)
  have he' : P[Z * D.value g t | F s] =ᵐ[P] Z * D.value g s :=
    (condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable (hi t)
      (value_int D h t)).trans (EventuallyEq.rfl.mul he)
  simp_rw [mul_sub]
  refine ⟨(hi t).sub (hi s),?_⟩
  erw [integral_sub (hi t).integrableOn (hi s).integrableOn,
    ← setIntegral_condExp (F.le s) (hi t) hB,sub_eq_zero]
  exact integral_congr_ae (ae_restrict_of_ae he')

theorem finite_event (h : SimpleWindow a F g) (hn : ∀ z, 0 ≤ g z) {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set Ω} (hB : MeasurableSet[F s] B) :
    (∫ ω in B, density a g (D.value g) t ω ∂P) =
      ∫ ω in B, density a g (D.value g) s ω ∂P := by
  obtain ⟨A,hA⟩ := h.support
  have hc : Continuous (mass A) := continuous_iff_continuousAt.mpr fun t =>
    (ENNReal.continuousAt_toReal (mass_fin A t)).comp
      (clockMass_continuous A.finite).continuousAt
  have hm : Monotone (mass A) := fun _ y hxy =>
    ENNReal.toReal_mono (mass_fin A y) (clockMass_mono a A.carrier hxy)
  let M := (intensity a).real A.carrier
  apply bisect (f := fun r => ∫ ω in B, density a g (D.value g) r ω ∂P)
    hc hm hst (Real.exp M * (2 + Real.exp M))
  intro x y hx hxy
  obtain ⟨hi,he⟩ := cancel D (jump_window h hn) hxy (F.mono hx _ hB)
    (density_meas D h x) (density_bound D h hn hA x)
  obtain ⟨hj,hj'⟩ := mean_err D (slab A x y) M
  have hk := local_error D h hn hA hxy
  have hnn := hk.mono fun ω hw => (abs_nonneg _).trans hw
  have ix := (density_int D h hn x).integrableOn (s := B)
  have iy := (density_int D h hn y).integrableOn (s := B)
  erw [← mass_diff A hxy,← hj',← integral_sub iy ix,← add_zero (∫ ω in B,
    density a g (D.value g) y ω - density a g (D.value g) x ω ∂P),← he,
    ← integral_add (iy.sub ix) hi.integrableOn]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hj.integrableOn
      (ae_restrict_of_ae hk)).trans (setIntegral_le_integral hj hnn))

omit m in
theorem area_zero (a : Index) (g : Ω × Point → ℝ) (ω : Ω) : area a g 0 ω = 0 := by
  have hv : intensity a (before 0) = 0 := by
    simpa [clockMass,before] using clockMass_zero a univ
  simp [area,Measure.restrict_eq_zero.mpr hv]

theorem finite_mean (h : SimpleWindow a F g) (hn : ∀ z, 0 ≤ g z) (t : ℝ≥0)
    {B : Set Ω} (hB : MeasurableSet[F 0] B) :
    (∫ ω in B, density a g (D.value g) t ω ∂P) = P.real B := by
  rw [finite_event D h hn (show 0 ≤ t from bot_le) hB]
  have hz := (D.value_ae h 0).trans (D.process_zero h.pred h.square)
  calc
    _ = ∫ _ in B, (1:ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hz] with ω hw
      simp [density,hw,area_zero]
    _ = _ := by simp

end Unified.Stable.Laplace
