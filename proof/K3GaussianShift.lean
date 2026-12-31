import K3Gaussian
import K3Real
import Unified.MildDensity
import Unified.DotTakeover.Group13AbsorbingJoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Group13.Absorbing
open Theory05.Walsh Unified.Local19 Unified.Local19.AbsorptionSign
open scoped NNReal ENNReal
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [F.IsRightContinuous] [F.IsComplete P] [F.IsComplete Q]
    (W : WhiteNoise P F) (V : WhiteNoise Q F)
    {δ T : ℝ≥0} {f : AbsorptionSign.Test}
    {ι : Type*} [Countable ι]

theorem transfer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ E) (hf : Continuous (⇑f)) (sf : HasCompactSupport (⇑f))
    (hq : Q ≪ P) (hv : V.value = Noise.value W (control f δ))
    {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E}
    (ph : Tail.Pred F H) (h : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞)
    (hm : Tail.Walsh W b ph h M) :
    ∃ N : ℝ≥0 → Ω → E, Tail.Walsh V b ph (h.filter_mono hq.ae_le) N ∧
      ∀ᵐ ω ∂Q, ∀ t, Integrable (Theory05.Walsh.Shift.Vector.product
          (Tail.window 0 T H) (control f δ) ω) (Theory05.Walsh.slab t) ∧
        M t ω = N t ω + Real.sqrt 2 • ∫ z, Theory05.Walsh.Shift.Vector.product
          (Tail.window 0 T H) (control f δ) ω z ∂Theory05.Walsh.slab t := by
  let u : Paths.Field Ω := fun _ _ _ => 0
  have hu : Paths.PredictableField F.predictable u := by
    unfold Paths.PredictableField u
    exact measurable_const
  obtain ⟨N,hN⟩ := Tail.walsh_exists b V ph (h.filter_mono hq.ae_le)
  exact ⟨N,hN,Theory05.Walsh.Shift.Vector.window_pair W V b regular hq hv
    (kernel_pred hf.neg.measurable hu 1 1 δ)
    (kernel_local P hf.neg sf.neg u (le_refl (1:ℝ)) 1 δ) ph h hm hN⟩


theorem drift_scalar {γ x t : ℝ} (hd : 0 < δ) (ht : t ∈ Ioc (0:ℝ) 1)
    (u : Paths.Field Ω) (ω : Ω) (U : Source)
    (hu : ∀ᵐ v ∂volume.restrict (Ioc (0:ℝ) t), ∀ᵐ y ∂volume,
      (u ((δ:ℝ)*v).toNNReal ω y : ℝ) = U (v,y))
    (he : (T:ℝ) = δ*t)
    (hi : Integrable (Theory05.Walsh.Shift.Vector.product
      (Tail.window 0 T (pole T x γ u)) (control f δ) ω) (Theory05.Walsh.slab T)) :
    Real.sqrt 2 • (∫ z, Theory05.Walsh.Shift.Vector.product
      (Tail.window 0 T (pole T x γ u)) (control f δ) ω z ∂Theory05.Walsh.slab T) =
      -convolution δ (sink γ f U) t x := by
  let D := Theory05.Walsh.Shift.Vector.product
    (Tail.window 0 T (pole T x γ u)) (control f δ) ω
  let G : ℝ → ℝ := fun s => ∫ y, D (s,y)
  have hp : (0:ℝ) < δ := NNReal.coe_pos.mpr hd
  have int : (∫ z, D z ∂Theory05.Walsh.slab T) =
      (δ:ℝ) * ∫ v in Ioc (0:ℝ) t, G (δ*v) := by
    rw [Theory05.Walsh.slab,integral_prod D hi]
    change (∫ s in Ioc (0:ℝ) T, G s) = _
    rw [← intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_comp_mul_left G hp.ne',mul_zero,← he,
      intervalIntegral.integral_of_le (show (0:ℝ) ≤ (T:ℝ) from T.2),smul_eq_mul]
    field_simp
  change Real.sqrt 2 • (∫ z, D z ∂Theory05.Walsh.slab T) = _
  rw [int,smul_eq_mul,← mul_assoc,← integral_const_mul,AbsorptionSign.convolution,recent,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hu,ae_restrict_mem measurableSet_Ioc] with v hv hvt
  have h₁ : 0 < (δ:ℝ)*v := mul_pos hp hvt.1
  have h₂ : ((δ:ℝ)*v).toNNReal ∈ Ioc 0 T :=
    ⟨Real.toNNReal_pos.mpr h₁,Real.toNNReal_le_iff_le_coe.mpr
      ((mul_le_mul_of_nonneg_left hvt.2 hp.le).trans_eq he.symm)⟩
  have h₃ : T ≤ δ := NNReal.coe_le_coe.mp (he.trans_le (mul_le_of_le_one_right hp.le ht.2))
  unfold G mat K
  rw [← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  simp only [D,Theory05.Walsh.Shift.Vector.product,readAt,Tail.window,ite_eq_left h₂,pole,
    smul_eq_mul,Real.coe_toNNReal _ h₁.le,hy,row,AbsorptionSign.sink,he,mul_sub]
  have hs := sign f (δ:=δ) (s:=((δ:ℝ)*v).toNNReal) ⟨h₂.1,h₂.2.trans h₃⟩ ω y
  rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*b*d by intros; ring,hs]
  field_simp
  <;> ring

theorem scalar {γ x t : ℝ} (hd : 0 < δ) (ht : t ∈ Ioc (0:ℝ) 1)
    (b : HilbertBasis ι ℝ ℝ) (hf : Continuous (⇑f)) (sf : HasCompactSupport (⇑f))
    (hq : Q ≪ P) (hv : V.value = Noise.value W (control f δ))
    {u : Paths.Field Ω} {M : ℝ≥0 → Ω → ℝ} (he : (T:ℝ) = δ*t)
    (ph : Tail.Pred F (pole T x γ u))
    (h : ∀ᵐ ω ∂P, Tail.clock 2 0 T (pole T x γ u) ω ≠ ∞)
    (hm : Tail.Walsh W b ph h M)
    {U : Ω → Source} {g : Ω → ℝ → ℝ} {v : Ω → ℝ}
    (hu : ∀ᵐ ω ∂Q, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1), ∀ᵐ y ∂volume,
      (u ((δ:ℝ)*r).toNNReal ω y : ℝ) = U ω (r,y))
    (orig : ∀ᵐ ω ∂P, v ω = K (T:ℝ) (g ω) x + M T ω) :
    ∃ N : ℝ≥0 → Ω → ℝ, Tail.Walsh V b ph (h.filter_mono hq.ae_le) N ∧
      ∀ᵐ ω ∂Q, v ω = mild δ γ f (g ω) (U ω) (t,x) + N T ω := by
  obtain ⟨N,hN,hMN⟩ := transfer W V b hf sf hq hv ph h hm
  refine ⟨N,hN,?_⟩
  filter_upwards [hu,hMN,hq.ae_le orig] with ω hω hpair h0
  have drift := drift_scalar hd ht u ω (U ω)
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hω)
    he (hpair T).1
  rw [h0,(hpair T).2,drift]
  simp only [mild,he]
  ring

theorem reader {α : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (path : Paths.PathData P F α μ X u) (hq : Q ≪ P) (b : ℝ≥0) (hd : 0 < δ) :
    ∃ U : Ω → Plane → ℝ≥0, Measurable (Function.uncurry U) ∧
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ ω ∂Q, (X ((b:ℝ)+δ*t).toNNReal ω : Measure ℝ) =
        Paths.densityMeasure (fun y => U ω (t,y))) ∧
      ∀ᵐ ω ∂Q, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1), ∀ᵐ y ∂volume,
        u (b+((δ:ℝ)*r).toNNReal) ω y = U ω (r,y) := by
  obtain ⟨U,hm,_,hU⟩ := SHEUnified.K3.Density.read_states
    (X:=X) (fun _ => path.adapted.measurable) path.cadlag b δ
  have hp : (0:ℝ) < δ := NNReal.coe_pos.mpr hd
  refine ⟨U,hm,?_,?_⟩
  · intro t ht
    obtain ⟨v,_,hv⟩ := path.fixed ((b:ℝ)+δ*t).toNNReal
      (Real.toNNReal_pos.mpr (add_pos_of_nonneg_of_pos b.2 (mul_pos hp ht.1)))
    apply hq.ae_le
    filter_upwards [hU,hv] with ω hw h
    apply hw
    rw [h.2]
    exact withDensity_absolutelyContinuous _ _
  · have q : QuasiMeasurePreserving (fun r : ℝ => (b:ℝ)+δ*r) volume volume :=
      (measurePreserving_add_left volume (b:ℝ)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hp.ne')
    have maps : MapsTo (fun r : ℝ => (b:ℝ)+δ*r) (Ioc (0:ℝ) 1)
        (Ioc (0:ℝ) ((b+δ:ℝ≥0):ℝ)) := by
      intro r hr
      exact ⟨add_pos_of_nonneg_of_pos b.2 (mul_pos hp hr.1),
        add_le_add_right (mul_le_of_le_one_right hp.le hr.2) _⟩
    apply hq.ae_le
    filter_upwards [hU,Mild.current_density path (b+δ)] with ω hw hc
    filter_upwards [(q.restrict maps).ae hc,ae_restrict_mem measurableSet_Ioc] with r h hr
    have eq : ((b:ℝ)+δ*r).toNNReal = b+((δ:ℝ)*r).toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (maps hr).1.le,NNReal.coe_add,Real.coe_toNNReal _ (mul_pos hp hr.1).le]
    have h' := hw r (by rw [h]; exact withDensity_absolutelyContinuous _ _)
    have hdens := h.symm.trans h'
    rw [eq] at hdens
    have m₁ : Measurable (u (b+((δ:ℝ)*r).toNNReal) ω) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      have mu : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := path.predictable
      exact mu.comp ((measurable_const (a:=(b+((δ:ℝ)*r).toNNReal,ω))).prodMk measurable_id)
    have m₂ : Measurable (fun y => U ω (r,y)) :=
      hm.comp (show Measurable (fun y : ℝ => (ω,r,y)) by fun_prop)
    have H := (withDensity_eq_iff_of_sigmaFinite m₁.coe_nnreal_ennreal.aemeasurable
      m₂.coe_nnreal_ennreal.aemeasurable).mp hdens
    filter_upwards [H] with y hy using ENNReal.coe_injective hy

#print axioms reader
#print axioms scalar
#print axioms transfer
#print axioms drift_scalar
end SHEUnified.K3.White