import Group07.CountGrid
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

/-- The integrand of the ordinary compensated integral, before passing
to any L² class or assuming any moment of the field. -/
def weightedHeat (T : ℕ) : ℝ × ℝ≥0 × ℝ → H T :=
  fun x => x.1 • Function.uncurry (kernel T) x.2

def scalarKernel (T : ℕ) (b : Scheme 2) (γ : ℝ) (k : ℕ) (v : Paths.Field Ω) :
    Ω × Plane → H T :=
  weightedHeat T ∘ (fun p =>
    ((coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal,p.2.1.toNNReal,p.2.2))

theorem scaled_kernel_cont (T : ℕ) : Continuous (weightedHeat T) :=
  continuous_fst.smul ((kernel_cont T).comp continuous_snd)

theorem scalarKernel_args (b : Scheme 2) (γ : ℝ)
    (k : ℕ) (hp : Paths.PredictableField F.predictable v) :
    Measurable (fun p : Ω × Plane =>
      ((coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal,p.2.1.toNNReal,p.2.2)) :=
  (clip_meas b γ k measurable_snd.snd (SHEClosed.Weighted.field_measurable F hp)).prodMk
    ((measurable_real_toNNReal.comp measurable_snd.fst).prodMk measurable_snd.snd)

theorem weightedHeat_meas (T : ℕ) : Measurable (weightedHeat T) :=
  (scaled_kernel_cont T).measurable

theorem scalarKernel_meas (T : ℕ) (b : Scheme 2) (γ : ℝ)
    (k : ℕ) (hp : Paths.PredictableField F.predictable v) :
    Measurable (scalarKernel T b γ k v) :=
  (weightedHeat_meas T).comp (scalarKernel_args b γ k hp)

omit m in
theorem scalarKernel_apply (T : ℕ) (b : Scheme 2) (γ : ℝ)
    (k : ℕ) (v : Paths.Field Ω) (p : Ω × Plane) :
    scalarKernel T b γ k v p =
      (coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal •
        kernel T p.2.1.toNNReal p.2.2 := rfl

theorem scalarKernel_mem [IsProbabilityMeasure P] (T : ℕ) (b : Scheme 2)
    (h : Admissible 2 γ) (k : ℕ) (hp : Paths.PredictableField F.predictable v) :
    MemLp (scalarKernel T b γ k v) 2 (P.prod (Clock.spaceTime T)) := by
  have hm := scalarKernel_meas T b γ k hp
  let S : Set (Ω × Plane) := univ ×ˢ univ ×ˢ Icc (-(k:ℝ)) k
  have hs : MeasurableSet S := MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Icc)
  have hf : P.prod (Clock.spaceTime T) S ≠ ∞ := by
    unfold S
    rw [Measure.prod_prod,measure_univ,one_mul,Clock.spaceTime,Measure.prod_prod,
      Measure.restrict_apply_univ,Real.volume_Icc,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨R,hR,hb⟩ := kernel_bounded T
  refine (memLp_indicator_const 2 hs.nullMeasurableSet ((k:ℝ)^γ*R)
    (Or.inr hf)).of_le hm.aestronglyMeasurable ?_
  filter_upwards with p
  by_cases hy : |p.2.2| ≤ (k:ℝ)
  · rw [indicator_of_mem (show p ∈ S from ⟨mem_univ _,mem_univ _,abs_le.mp hy⟩),
      scalarKernel_apply,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ)^γ * R)]
    exact mul_le_mul (mark_bound b h.range.1 h.range.2 _ _) (hb _ _) (norm_nonneg _) (by positivity)
  · simp [scalarKernel_apply,Conditional.coefficient,hy]

/-- The quantity in the convergence-in-probability formulation is an
extended norm. In particular an invalid raw field cannot disappear through
an encoding that assigns a default value to a non-L² input. -/
def scalarError (T : ℕ) (f : Ω → Plane → ℝ) (d : H T) (Z : Ω → H T) (ω : Ω) :=
  eLpNorm (f ω - ((d + Z ω : H T) : Plane → ℝ)) 2 (Clock.spaceTime T)

omit m in
theorem scalarError_tri (f : Ω → Plane → ℝ) (d : H T)
    (Y Z : Ω → H T) (ω : Ω) :
    scalarError T f d Y ω ≤ scalarError T f d Z ω + edist (Z ω) (Y ω) := by
  have he : edist (Z ω) (Y ω) =
      edist (d + Z ω) (d + Y ω) := by rw [edist_dist,edist_dist,dist_add_left]
  rw [he,Lp.edist_def,scalarError,scalarError]
  refine le_trans ?_ (eLpNorm_add_le (by norm_num : 1 ≤ (2:ℝ≥0∞)))
  rw [sub_add_sub_cancel]

theorem scalarError_unique [IsProbabilityMeasure P] (f : Ω → Plane → ℝ) (d : H T)
    {Z : ℕ → Lp (H T) 2 P} {Y : Lp (H T) 2 P} (hl : Tendsto Z atTop (𝓝 Y))
    (he : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun j => P {ω | ε ≤ scalarError T f d (Z j) ω})
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ((d + Y ω : H T) : Plane → ℝ) =ᵐ[Clock.spaceTime T] f ω := by
  have ht := tendstoInMeasure_of_tendsto_Lp hl
  have hzero (ε : ℝ≥0∞) (hε : 0 < ε) : P {ω | ε ≤ scalarError T f d Y ω} = 0 := by
    have hp := ENNReal.half_pos hε.ne'
    have lim := (he _ hp).add (ht _ hp)
    rw [zero_add] at lim
    apply le_antisymm (ge_of_tendsto lim (Eventually.of_forall fun j => ?_)) bot_le
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    by_contra h
    have h1 : scalarError T f d (Z j) ω < ε/2 := lt_of_not_ge fun a => h (Or.inl a)
    have h2 : edist (Z j ω) (Y ω) < ε/2 := lt_of_not_ge fun a => h (Or.inr a)
    exact (not_le.mpr ((scalarError_tri f d Y (Z j) ω).trans_lt
      ((ENNReal.add_lt_add h1 h2).trans_eq (ENNReal.add_halves ε)))) hω
  let b (n : ℕ) := ENNReal.ofReal (1 / ((n:ℝ)+1))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hf (n : ℕ) : ∀ᵐ ω ∂P, scalarError T f d Y ω < b n := by
    rw [ae_iff]
    simpa only [not_lt] using hzero (b n) (by unfold b; positivity)
  filter_upwards [ae_all_iff.mpr hf] with ω hw
  have h0 : scalarError T f d Y ω = 0 := le_antisymm
    (ge_of_tendsto hb (Eventually.of_forall fun n => (hw n).le)) bot_le
  have h1 := (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp h0
  filter_upwards [h1] with z hz
  exact (sub_eq_zero.mp hz).symm

/-- Formulation without any H-valued limit in the hypotheses. It is the
usual elementary convergence definition of the finite stochastic convolution.
Only the input has L² convergence. No field moment or mean is assumed. -/
def GridEquation (D : PlaneNoise P F k) (μ : FiniteMeasure ℝ) (b : Scheme 2)
    (hk : 0 < k) (γ : ℝ) (v : Paths.Field Ω) (T : ℕ) : Prop :=
  ∃ (J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))) (Z : ℕ → Lp (H T) 2 P),
    CommonGrids D T J Z ∧
    Tendsto (fun j => eLpNorm ((J j : Ω × Plane → H T) - scalarKernel T b γ k v)
      2 (P.prod (Clock.spaceTime T))) atTop (𝓝 0) ∧
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun j => P {ω | ε ≤
      scalarError T (fun x => value (slices v x)) (deterministic T μ hk) (Z j) ω})
        atTop (𝓝 0)

theorem native_of_grid [IsProbabilityMeasure P] {D : PlaneNoise P F k}
    {μ : FiniteMeasure ℝ} {b : Scheme 2} {hk : 0 < k} (h : Admissible 2 γ)
    (hp : Paths.PredictableField F.predictable v) (hs : GridEquation D μ b hk γ v T) :
    NativeMild D μ b hk γ v T := by
  obtain ⟨J,Z,grid,hJ,he⟩ := hs
  have hm := scalarKernel_mem (P:=P) T b h k hp
  let G := hm.toLp _
  have hG : (G : Ω × Plane → H T) =ᵐ[P.prod (Clock.spaceTime T)] scalarKernel T b γ k v :=
    hm.coeFn_toLp
  have hi : Tendsto J atTop (𝓝 G) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    refine hJ.congr fun j => ?_
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hG.symm)
  have step (j : ℕ) : SimpleCount P (Clock.spaceTime T) T k D.count (J j) (Z j) := by
    obtain ⟨_,_,ha⟩ := grid j j
    exact (ordered_to_simple (paired_column ha true)).1
  have diff (i j : ℕ) : SimpleCount P (Clock.spaceTime T) T k D.count (J i-J j) (Z i-Z j) := by
    obtain ⟨_,_,ha⟩ := grid i j
    exact (ordered_to_simple (paired_difference ha)).1
  obtain ⟨Y,hY,_⟩ := count_graph_exists hk step diff hi
  exact ⟨G,J,Z,Y,hG,grid,hi,tendstoInMeasure_of_tendsto_Lp hY,
    scalarError_unique _ _ hY he⟩

end SHEUnified.K2

#check SHEUnified.K2.scalarKernel_args
#print axioms SHEUnified.K2.scalarKernel_args
#check SHEUnified.K2.weightedHeat_meas
#print axioms SHEUnified.K2.weightedHeat_meas
#check SHEUnified.K2.scalarKernel_apply
#print axioms SHEUnified.K2.scalarKernel_apply
#check SHEUnified.K2.scaled_kernel_cont
#print axioms SHEUnified.K2.scaled_kernel_cont
#check SHEUnified.K2.scalarKernel_meas
#print axioms SHEUnified.K2.scalarKernel_meas
#check SHEUnified.K2.scalarKernel_mem
#print axioms SHEUnified.K2.scalarKernel_mem
#check SHEUnified.K2.scalarError_tri
#print axioms SHEUnified.K2.scalarError_tri
#check SHEUnified.K2.scalarError_unique
#print axioms SHEUnified.K2.scalarError_unique
#check SHEUnified.K2.native_of_grid
#print axioms SHEUnified.K2.native_of_grid
