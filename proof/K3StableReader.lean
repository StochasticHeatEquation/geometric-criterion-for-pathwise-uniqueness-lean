import K3OriginalPole
import Unified.Local17.JumpRoot
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Theory10 Group13.Band Unified.Local19
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {T d : ℝ≥0} {f : AbsorptionSign.Test}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {ι : Type*} [Countable ι]

open Group13.Absorbing SHEClosed.Actual White
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {g : Ω → ℝ → ℝ}

open Unified.Local19.AbsorptionSign
theorem stable_reader (sol : LocalSolution D γ μ X u)
    (b δ : ℝ≥0) (hd : 0 < δ) (basis : HilbertBasis ι ℝ ℝ)
    (sf : HasCompactSupport (⇑f)) (nf : ∀ x, 0 ≤ f x)
    (mg : Measurable (Function.uncurry g))
    (hg : ∀ᵐ ω ∂P, Integrable (g ω) ∧ 0 ≤ᵐ[volume] g ω ∧
      (X b ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g ω y))) :
    let B := remove a 0 δ hd f.continuous sf nf
    let V := shiftedD D b
    let Q := P[|absent V B]
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos V B).ne'
    letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
    ∃ (U : Ω → Plane → ℝ≥0) (η : ℝ → Ω → ℝ → ℝ),
      Measurable (Function.uncurry U) ∧
      (∀ t > 0, Measurable (Function.uncurry (η t))) ∧
      (∀ t : ℝ, 0 < t → ∀ x, ∃ J : ℝ≥0 → Ω → ℝ,
        (complete_driver V B).IsJump basis (pole t.toNNReal x γ (after b u)) 0 t.toNNReal J ∧
        (fun w => η t w x) =ᵐ[Q] J t.toNNReal) ∧
      (∀ᵐ w ∂Q, (X (b+δ) w : Measure ℝ) = Paths.densityMeasure (fun y => U w (1,y))) ∧
      (∀ᵐ w ∂Q, Integrable (fun p => (U w p : ℝ)) slab) ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂volume, ∀ᵐ w ∂Q,
        (U w (t,x) : ℝ) = mild δ γ f (g w) (fun p => U w p) (t,x) + η (δ*t) w x := by
  intro B V Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos V B).ne'
  have hq : Q ≪ P := cond_absolutelyContinuous
  have hu : Paths.PredictableField (later F b).predictable (after b u) :=
    Unified.Shift.field (τ:=fun _ => b) (isStoppingTime_const F b) sol.paths.predictable
  obtain ⟨U,mu,rep,hu'⟩ := reader sol.paths (Measure.AbsolutelyContinuous.refl P) b hd
  let η := fun (t : ℝ) (ω : Ω) (x : ℝ) =>
    if h : 0 < t then
      (SHEClosed.Actual.profile X (show 0 < b+t.toNNReal from
        add_pos_of_nonneg_of_pos b.2 (Real.toNNReal_pos.mpr h)) x ω : ℝ) -
        K (t.toNNReal:ℝ) (g ω) x - correction (after b u) f γ δ t.toNNReal ω x
    else 0

  have int (t : ℝ) (ht : 0 < t) (x : ℝ) : ∀ᵐ w ∂Q,
      Integrable (src f δ t.toNNReal (pole t.toNNReal x γ (after b u)) w)
        (Theory05.Walsh.slab t.toNNReal) :=
    ((pole_clock sol b t.toNNReal (Real.toNNReal_pos.mpr ht) x).filter_mono hq.ae_le).mono
      fun w hw => src_int (pole_pred hu _ _ _) sf δ hw
  refine ⟨U,η,mu,?_,?_,?_,hq.ae_le (reader_integrable sol.paths (Measure.AbsolutelyContinuous.refl P)
    b δ hd mu hu'),?_⟩
  · intro t ht
    have pos : 0 < b + t.toNNReal := add_pos_of_nonneg_of_pos b.2 (Real.toNNReal_pos.mpr ht)
    have mw : Measurable (Function.uncurry (SHEClosed.Actual.profile X pos)) :=
      (SHEClosed.Actual.stable_terminal sol.weakSolution pos).1.mono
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
    have h := pole_clock sol b t.toNNReal (Real.toNNReal_pos.mpr ht) x
    let ph := pole_pred hu t.toNNReal x γ
    obtain ⟨M,hM⟩ := Tail.jump_exists basis V ph MeasurableSet.univ h
    have h0 := original_pole sol b t.toNNReal (Real.toNNReal_pos.mpr ht) x basis hg hM
    obtain ⟨N,j,hN⟩ := vector_transfer hd sf nf basis ph h hM
    refine ⟨N,j,?_⟩
    filter_upwards [hq.ae_le h0,hN] with w hw hn
    simp only [η,dite_eq_left ht,hw,hn.2,correction,src]
    ring
  · have hr := rep 1 ⟨zero_lt_one,le_rfl⟩
    rw [mul_one,← NNReal.coe_add,Real.toNNReal_coe] at hr
    exact hq.ae_le hr
  intro t ht
  have ht' := mul_pos (NNReal.coe_pos.mpr hd) ht.1
  let S := ((δ:ℝ)*t).toNNReal
  have hs : 0 < S := Real.toNNReal_pos.mpr ht'
  have he : (S:ℝ) = δ*t := Real.coe_toNNReal _ ht'.le
  have sum : ((b:ℝ)+δ*t).toNNReal = b+S := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg b) ht'.le),NNReal.coe_add,he]
  have pos : 0 < b+S := add_pos_of_nonneg_of_pos b.2 hs
  let w := SHEClosed.Actual.profile X pos
  have mw : Measurable (Function.uncurry w) :=
    (SHEClosed.Actual.stable_terminal sol.weakSolution pos).1.mono
      (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have eq : ∀ᵐ x ∂volume, ∀ᵐ ω ∂Q, U ω (t,x) = w x ω := by
    apply slice_unique mu t mw
    have rep' := rep t ht
    rw [sum] at rep'
    have hdens := SHEClosed.Actual.stable_density sol.weakSolution pos
    filter_upwards [hq.ae_le rep',hq.ae_le hdens] with ω hx hw
    exact hx.symm.trans hw
  filter_upwards [eq] with x hx

  filter_upwards [hx,hq.ae_le hu',int _ ht' x] with z hz hzw iz
  have vv : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) t), ∀ᵐ y ∂volume,
      (after b u ((δ:ℝ)*r).toNNReal z y : ℝ) = (U z (r,y) : ℝ) :=
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hzw).mono
      fun r hr => hr.mono fun y hy => congrArg NNReal.toReal hy
  have drift := drift_scalar hd ht (after b u) z (fun p => (U z p : ℝ)) vv he iz
  change (U z (t,x) : ℝ) = _ + η (δ*t) z x
  rw [hz]
  change correction (after b u) f γ δ S z x = _ at drift
  simp only [η,dite_eq_left ht']
  change (w x z : ℝ) = _ + ((w x z : ℝ) - K (S:ℝ) (g z) x - correction (after b u) f γ δ S z x)
  rw [drift,mild,he]
  ring
#print axioms stable_reader
end SHEUnified.K3.Cut