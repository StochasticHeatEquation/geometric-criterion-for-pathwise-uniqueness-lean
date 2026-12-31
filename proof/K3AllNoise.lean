import K3TerminalPair
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ι : Type*} [Countable ι]

theorem pole_finite (sol : Gaussian.Solution W γ μ X u) (b T : ℝ≥0) (ht : 0 < T)
    (x : ℝ) : ∀ᵐ ω ∂P, Tail.clock 2 0 T (pole T x γ (after b u)) ω ≠ ∞ := by
  have hpos : 0 < b+T := add_pos_of_nonneg_of_pos b.2 ht
  obtain ⟨p,l,_⟩ := ((SHEClosed.Actual.gaussian_terminal sol.weakSolution hpos).2 x).2
  have eq : Tail.window 0 T (pole T x γ (after b u)) =
      stopField (fun _ => (T : WithTop ℝ≥0))
        (fun s ω y => SHEClosed.Actual.probe u γ ((b+T:ℝ≥0):ℝ) x (b+T) (b+s) ω y) := by
    simpa only [Real.inner_apply,one_mul] using post_probe b T x γ u
  filter_upwards [Unified.Shift.local_shift (fun _ : Ω => b) l T] with ω hw
  rw [Tail.clock_two,← Tail.energy_window,Tail.scalar_energy,eq]
  apply ne_top_of_le_ne_top hw
  unfold pathEnergy
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h : 0 < s.toNNReal ∧ s.toNNReal ≤ T :=
    ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  simp only [spatialEnergy,stopField,WithTop.coe_le_coe,ite_eq_left h,Unified.Shift.shiftH]
  exact le_rfl

def correction (u : Paths.Field Ω) (f : AbsorptionSign.Test) (γ : ℝ) (δ T : ℝ≥0)
    (ω : Ω) (x : ℝ) :=
  Real.sqrt 2 • (∫ z, Theory05.Walsh.Shift.Vector.product
    (Tail.window 0 T (pole T x γ u)) (control f δ) ω z ∂Theory05.Walsh.slab T)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem correction_meas (hu : Paths.PredictableField F.predictable u)
    (f : AbsorptionSign.Test) (γ : ℝ) (δ T : ℝ≥0) :
    Measurable (Function.uncurry (correction u f γ δ T)) := by
  have mu : Measurable (fun p : (Ω × ℝ) × Plane =>
      (u p.2.1.toNNReal p.1.1 p.2.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((SHEClosed.Weighted.field_measurable F hu).comp
      (measurable_fst.fst.prodMk measurable_snd))
  have mc : Measurable (fun p : (Ω × ℝ) × Plane =>
      control f δ p.2.1.toNNReal p.1.1 p.2.2) := by
    have h : Paths.PredictableField F.predictable (fun _ _ _ => (0:ℝ≥0)) := by
      unfold Paths.PredictableField
      exact measurable_const
    have k : Tail.Pred F (control f δ) :=
      Theory05.Walsh.kernel_pred f.continuous.neg.measurable h 1 1 δ
    exact k.meas.comp (measurable_fst.fst.prodMk measurable_snd)
  have mp : Measurable (fun p : (Ω × ℝ) × Plane =>
      pole T p.1.2 γ u p.2.1.toNNReal p.1.1 p.2.2) :=
    (mkern (by fun_prop) (by fun_prop)).mul (mu.pow_const _)
  have ms : MeasurableSet {p : (Ω × ℝ) × Plane | p.2.1.toNNReal ∈ Ioc 0 T} :=
    (measurable_real_toNNReal.comp measurable_snd.fst) measurableSet_Ioc
  have h : Measurable (fun p : (Ω × ℝ) × Plane =>
      Theory05.Walsh.Shift.Vector.product (Tail.window 0 T (pole T p.1.2 γ u))
        (control f δ) p.1.1 p.2) :=
    mc.smul (Measurable.ite ms mp measurable_const)
  have : SFinite (Theory05.Walsh.slab T) := by unfold Theory05.Walsh.slab; infer_instance
  exact (measurable_const (a:=Real.sqrt 2)).smul
    (h.stronglyMeasurable.integral_prod_right' (ν:=Theory05.Walsh.slab T)).measurable

theorem all_noise (sol : Gaussian.Solution W γ μ X u)
    (b δ : ℝ≥0) (basis : HilbertBasis ι ℝ ℝ)
    {f : AbsorptionSign.Test} (sf : HasCompactSupport (⇑f))
    {Q : Measure Ω} [IsProbabilityMeasure Q] [(later F b).IsComplete Q]
    (hq : Q ≪ P) (V : WhiteNoise Q (later F b))
    (hv : V.value = Theory05.Walsh.Noise.value (Unified.Shift.white W b) (control f δ))
    {g : Ω → ℝ → ℝ} (mg : Measurable (Function.uncurry g))
    (hg : ∀ᵐ ω ∂P, Integrable (g ω) ∧ 0 ≤ᵐ[volume] g ω ∧
      (X b ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g ω y)))
    (hu : Paths.PredictableField (later F b).predictable (after b u)) :
    ∃ η : ℝ → Ω → ℝ → ℝ, (∀ t > 0, Measurable (Function.uncurry (η t))) ∧
      ∀ t : ℝ, 0 < t → ∀ x, ∃ (hL : ∀ᵐ w ∂Q,
        Tail.clock 2 0 t.toNNReal (pole t.toNNReal x γ (after b u)) w ≠ ∞)
        (L : ℝ≥0 → Ω → ℝ),
          Tail.Walsh V basis (pole_pred hu t.toNNReal x γ) hL L ∧
          (fun w => η t w x) =ᵐ[Q] L t.toNNReal := by
  let η := fun (t : ℝ) (ω : Ω) (x : ℝ) =>
    if h : 0 < t then
      (SHEClosed.Actual.profile X (show 0 < b+t.toNNReal from
        add_pos_of_nonneg_of_pos b.2 (Real.toNNReal_pos.mpr h)) x ω : ℝ) -
        K (t.toNNReal:ℝ) (g ω) x - correction (after b u) f γ δ t.toNNReal ω x
    else 0
  refine ⟨η,?_,?_⟩
  · intro t ht
    have pos : 0 < b + t.toNNReal := add_pos_of_nonneg_of_pos b.2 (Real.toNNReal_pos.mpr ht)
    have mw : Measurable (Function.uncurry (SHEClosed.Actual.profile X pos)) :=
      (SHEClosed.Actual.gaussian_terminal sol.weakSolution pos).1.mono
        (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
    have k : Measurable (fun p : (Ω × ℝ) × ℝ =>
        heatKernel (t.toNNReal:ℝ) (p.1.2-p.2) * g p.1.1 p.2) :=
      (mkern measurable_const (by fun_prop)).mul
        (mg.comp (measurable_fst.fst.prodMk measurable_snd))
    simp only [η,dite_eq_left ht]
    exact ((NNReal.continuous_coe.measurable.comp (mw.comp measurable_swap)).sub
      (k.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable).sub
      (correction_meas hu f γ δ t.toNNReal)
  · intro t ht x
    have h := pole_finite sol b t.toNNReal (Real.toNNReal_pos.mpr ht) x
    let ph := pole_pred hu t.toNNReal x γ
    obtain ⟨M,hM⟩ := Tail.walsh_exists basis (Unified.Shift.white W b) ph h
    have h0 := original_scalar sol b t.toNNReal (Real.toNNReal_pos.mpr ht) x basis hg hM
    obtain ⟨N,j,hN⟩ := transfer (Unified.Shift.white W b) V basis f.continuous sf hq hv ph h hM
    refine ⟨_,N,j,?_⟩
    filter_upwards [hq.ae_le h0,hN] with ω hω hw
    simp only [η,dite_eq_left ht,hω,(hw t.toNNReal).2,correction]
    ring

#print axioms pole_finite
#print axioms correction_meas
#print axioms all_noise
end SHEUnified.K3.White