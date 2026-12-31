import Unified.TailWhite

/-! Basis-free scalar testing of the Hilbert-valued Walsh integral by arbitrary
vectors. The common stopping times are those of the norm of the windowed input. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] {ι : Type*} [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {b : HilbertBasis ι ℝ E} (W : WhiteNoise P F)
    {H : ℝ≥0 → Ω → ℝ → E} {r T : ℝ≥0}
    (h : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞)

namespace Scalar

def test (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (x : E) :=
  timeWindow r T (fun s ω y => ⟪x,H s ω y⟫_ℝ)

def control (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) :=
  timeWindow r T (fun s ω y => ‖H s ω y‖)

omit m [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem test_eq (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (x : E) :
    test r T H x = fun s ω y => ⟪x,window r T H s ω y⟫_ℝ := by
  funext s ω y
  simp only [test,timeWindow,window]
  split_ifs <;> simp

omit [SecondCountableTopology E] [CompleteSpace E] [F.IsRightContinuous] in
include h in
theorem test_pred (r T : ℝ≥0) (x : E) : PredictableField F (test r T H x) :=
  PredictableField.timeWindow (H := fun s ω y => ⟪x,H s ω y⟫_ℝ)
    (Measurable.comp (show Measurable (fun v => ⟪x,v⟫_ℝ) from by fun_prop) h) r T

omit [SecondCountableTopology E] [CompleteSpace E] [InnerProductSpace ℝ E] [F.IsRightContinuous] in
include h in
theorem control_pred (r T : ℝ≥0) : PredictableField F (control r T H) :=
  PredictableField.timeWindow (H := fun s ω y => ‖H s ω y‖)
    (Measurable.comp measurable_norm h) r T

omit [IsProbabilityMeasure P] [CompleteSpace E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
include hf in
theorem control_local : LocallySquareIntegrable P (control r T H) := by
  apply scalar_window_local
  filter_upwards [hf] with ω hw
  rw [clock_two] at hw
  simpa [windowEnergy] using hw

omit [IsProbabilityMeasure P] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
include hf in
theorem test_local (x : E) : LocallySquareIntegrable P (test r T H x) := by
  apply scalar_window_local
  filter_upwards [hf] with ω hw
  rw [clock_two] at hw
  have hfin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n:=2) (show ‖x‖ₑ ≠ ∞ from eNorm_ne_top)) hw
  unfold windowEnergy at *
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (show ‖x‖ₑ ≠ ∞ from eNorm_ne_top))] at hfin
  refine ne_top_of_le_ne_top hfin (lintegral_mono fun s => ?_)
  dsimp only
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (show ‖x‖ₑ ≠ ∞ from eNorm_ne_top))]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← mul_pow]
  apply pow_le_pow_left₀ zero_le
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)

def stop (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) := energyStop (control r T H)

omit [SecondCountableTopology E] [CompleteSpace E] [InnerProductSpace ℝ E] [F.IsComplete P] in
include h in
theorem stop_time (r T : ℝ≥0) (n : ℕ) : IsStoppingTime F (stop r T H n) :=
  (control_pred h r T).isStoppingTime_energyStop n

omit m [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem stop_bound (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (x : E) (n : ℕ) (p : ℝ × Ω × ℝ) :
    ‖zeroExtendField (stopField (stop r T H n) (test r T H x)) p‖ ≤
      ‖x‖ * ‖zeroExtendField (stopField (stop r T H n) (control r T H)) p‖ := by
  simp only [zeroExtendField,stopField,test,control,timeWindow]
  split_ifs <;> simp only [norm_zero,mul_zero,le_refl,norm_norm]
  exact norm_inner_le_norm _ _

omit [SecondCountableTopology E] [CompleteSpace E] [F.IsComplete P] in
include h in
theorem stop_mem (r T : ℝ≥0) (x : E) (n : ℕ) :
    MemLp (zeroExtendField (stopField (stop r T H n) (test r T H x))) 2
      (volume.prod (P.prod volume)) := by
  have hm := ((test_pred h r T x).stopField (stop_time h r T n)).measurable_zeroExtend
  exact (((control_pred h r T).memLp_energyStop n).norm.const_mul ‖x‖).mono'
    hm.aestronglyMeasurable (ae_of_all _ (stop_bound r T H x n))

def part (r T : ℝ≥0) (n : ℕ) (t : ℝ≥0) : E →ₗ[ℝ] Lp ℝ 2 P where
  toFun x := integralUpTo W ((test_pred h r T x).stopField (stop_time h r T n))
    (stop_mem h r T x n) t
  map_add' x y := by
    unfold integralUpTo predictableIntegral
    rw [← map_add]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp (stop_mem h r T (x+y) n) 0 t).toLp _ =
      (timeWindow_memLp (stop_mem h r T x n) 0 t).toLp _ +
        (timeWindow_memLp (stop_mem h r T y n) 0 t).toLp _
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with p
    simp only [Pi.add_apply,zeroExtendField,timeWindow,stopField,test,inner_add_left]
    split_ifs <;> simp
  map_smul' c x := by
    simp only [RingHom.id_apply]
    unfold integralUpTo predictableIntegral
    rw [← map_smul]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp (stop_mem h r T (c • x) n) 0 t).toLp _ =
      c • (timeWindow_memLp (stop_mem h r T x n) 0 t).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with p
    simp only [Pi.smul_apply,zeroExtendField,timeWindow,stopField,test,real_inner_smul_left,
      smul_eq_mul]
    split_ifs <;> simp

omit [SecondCountableTopology E] [CompleteSpace E] [F.IsComplete P] in
theorem part_cont (r T : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    Continuous (part W h r T n t) := by
  let hf := timeWindow_memLp ((control_pred h r T).memLp_energyStop (P:=P) n) 0 t
  refine ((part W h r T n t).mkContinuous ‖hf.toLp _‖ ?_).continuous
  intro x
  change ‖integralUpTo W ((test_pred h r T x).stopField (stop_time h r T n))
    (stop_mem h r T x n) t‖ ≤ _
  rw [integralUpTo,norm_predictableIntegral,mul_comm,← Real.norm_of_nonneg (norm_nonneg x),
    ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(timeWindow_memLp (stop_mem h r T x n) 0 t).coeFn_toLp,
    Lp.coeFn_smul ‖x‖ (hf.toLp _),hf.coeFn_toLp] with p he hs hm
  rw [he,hs,Pi.smul_apply,hm,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hp : p.1.toNNReal ∈ Ioc 0 t
  · simpa only [stop,zeroExtendField,timeWindow,ite_eq_left hp] using stop_bound r T H x n p
  simp [zeroExtendField,timeWindow,hp]

variable {W h hf} {M : ℝ≥0 → Ω → E}

theorem part_on_span (j : Walsh W b h hf M) (n : ℕ) (t : ℝ≥0) (x : E)
    (hx : x ∈ Submodule.span ℝ (range b)) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ stop r T H n ω →
      ⟪x,M t ω⟫_ℝ = Real.sqrt 2 * part W h r T n t x ω := by
  let L := part W h r T n t
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    filter_upwards [j.2.2, Gaussian.localIntegral_agrees_stop W (test_pred h r T (b i))
      (test_local hf (b i)) (stop_time h r T n) (stop_mem h r T (b i) n) t]
      with ω he hw ht
    exact (he i t).trans (congrArg (Real.sqrt 2 * ·) (hw ht))
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω he _
    simp only [inner_zero_left,map_zero,he,Pi.zero_apply,mul_zero]
  | add x y _ _ ihx ihy =>
    filter_upwards [ihx,ihy,Lp.coeFn_add (L x) (L y)] with ω he hf hw ht
    rw [inner_add_left,he ht,hf ht,map_add,hw,Pi.add_apply,mul_add]
  | smul c x _ ih =>
    filter_upwards [ih,Lp.coeFn_smul c (L x)] with ω he hw ht
    rw [real_inner_smul_left,he ht,map_smul,hw,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem part_eq (j : Walsh W b h hf M) (n : ℕ) (t : ℝ≥0) (x : E) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ stop r T H n ω →
      ⟪x,M t ω⟫_ℝ = Real.sqrt 2 * part W h r T n t x ω := by
  have hx : x ∈ closure (↑(Submodule.span ℝ (range b)) : Set E) := by
    change x ∈ (Submodule.span ℝ (range b)).topologicalClosure
    rw [b.dense_span]
    exact Submodule.mem_top
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp hx
  have ht := ((part_cont W h r T n t).tendsto x).comp hlim
  obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun i => part_on_span j n t (v (k i)) (hv (k i)),hl]
    with ω he hw hs
  have h₁ := (hlim.comp hk.tendsto_atTop).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=M t ω))
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun i => he i hs))
    (hw.const_mul (Real.sqrt 2))

theorem at_time (j : Walsh W b h hf M) (x : E) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ⟪x,M t ω⟫_ℝ =
      Real.sqrt 2 * localIntegral W (test_pred h r T x) (test_local hf x) t ω := by
  filter_upwards [((control_local hf).isLocalizingSequence (control_pred h r T)).tendsto_top,
    ae_all_iff.mpr fun n => part_eq j n t x,ae_all_iff.mpr fun n =>
      Gaussian.localIntegral_agrees_stop W (test_pred h r T x) (test_local hf x)
        (stop_time h r T n) (stop_mem h r T x n) t] with ω hw he hi
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  exact (he n hn.le).trans (congrArg (Real.sqrt 2 * ·) (hi n hn.le).symm)

end Scalar

variable {W h hf} {M : ℝ≥0 → Ω → E}

theorem Walsh.scalarize (j : Walsh W b h hf M) (x : E) :
    ∃ (hp : PredictableField F (fun t ω y => ⟪x,window r T H t ω y⟫_ℝ))
      (hl : LocallySquareIntegrable P (fun t ω y => ⟪x,window r T H t ω y⟫_ℝ)),
      ∀ᵐ ω ∂P, ∀ t, ⟪x,M t ω⟫_ℝ = Real.sqrt 2 * localIntegral W hp hl t ω := by
  rw [← Scalar.test_eq]
  refine ⟨Scalar.test_pred h r T x,Scalar.test_local hf x,?_⟩
  filter_upwards [ae_all_iff.mpr fun i => Scalar.at_time j x (denseSeq ℝ≥0 i)] with ω hw
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((continuous_const (y:=x)).inner (𝕜:=ℝ) (j.2.1 ω))
    (continuous_const.mul ((localIntegral_spec W (Scalar.test_pred h r T x)
      (Scalar.test_local hf x)).1.1 ω)) (funext hw))

/-- Two bases for the same integrand and white noise yield indistinguishable
processes. Only the testing basis needs a countability instance. -/
theorem Walsh.basis_independent [Countable ι] {κ : Type*} {c : HilbertBasis κ ℝ E}
    {N : ℝ≥0 → Ω → E} (j : Walsh W b h hf M) (k : Walsh W c h hf N) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  have he (i : ι) : ∀ᵐ ω ∂P, ∀ t, ⟪b i,M t ω⟫_ℝ = ⟪b i,N t ω⟫_ℝ := by
    obtain ⟨_,_,hm⟩ := j.scalarize (b i)
    obtain ⟨_,_,hn⟩ := k.scalarize (b i)
    filter_upwards [hm,hn] with ω hx hy t using (hx t).trans (hy t).symm
  filter_upwards [ae_all_iff.mpr he] with ω hw t
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw]

end Unified.Tail
#print axioms Unified.Tail.Scalar.part_cont
#print axioms Unified.Tail.Scalar.part_eq
#print axioms Unified.Tail.Walsh.scalarize
#print axioms Unified.Tail.Walsh.basis_independent
