import CriticalZoom

open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} {α γ b h k : ℝ}

noncomputable def pullbackNoise (h k γ b : ℝ) (u v : Paths.Field Ω)
    (t : ℝ≥0) (w : Ω) (y : ℝ) :=
  h^(k*γ) * (multiplier h k γ b u v t w y *
    (height h k u t w y - height h k v t w y) + remainderField h k γ b u v t w y)

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

theorem gaussianTruncated {W : WhiteNoise P F} (hx : Gaussian.Solution W γ μ X u)
    (hy : Gaussian.Solution W γ μ Y v) (hh : 0 < h) (hb : 0 < b) (k : ℝ)
    {S T : ℝ≥0} (st : S ≤ T) {r : ℝ} (hr : (T : ℝ) < r) (y : ℝ) :
    let H := fun t w z => slabTest S T r y (t,z) * pullbackNoise h k γ b u v t w z
    ∃ (p : PredictableField F H) (i : LocallySquareIntegrable P H),
      ∀ᵐ w ∂P, HeatStart.evolve (X T w) (r-T) y - HeatStart.evolve (Y T w) (r-T) y =
        HeatStart.evolve (X S w) (r-S) y - HeatStart.evolve (Y S w) (r-S) y +
          Real.sqrt 2 * localIntegral W p i T w := by
  intro H
  have eq : H = Gaussian.integrand γ u (slabTest S T r y) -
      Gaussian.integrand γ v (slabTest S T r y) := by
    funext t w z
    have hg : 0 < γ := lt_of_lt_of_le (by norm_num) hx.admissible.1
    simp only [H,Gaussian.integrand,Pi.sub_apply,← mul_sub]
    exact congrArg _ (splitCoefficient hh hb hg hx.admissible.2 k u v t w z).2.2.2.symm
  rw [eq]
  exact gaussianSlab hx hy st hr y

theorem stableTruncated {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hx : Stable.LocalSolution D γ μ X u) (hy : Stable.LocalSolution D γ μ Y v)
    (hh : 0 < h) (hb : 0 < b) (k : ℝ)
    {S T : ℝ≥0} (st : S ≤ T) {r : ℝ} (hr : (T : ℝ) < r) (y : ℝ) :
    let H := fun p : Ω × Stable.Point => slabTest S T r y (p.2.1,p.2.2.1) *
      pullbackNoise h k γ b u v p.2.1 p.1 p.2.2.1 * max p.2.2.2 0
    ∃ I, Stable.Compensated D H I ∧
      ∀ᵐ w ∂P, HeatStart.evolve (X T w) (r-T) y - HeatStart.evolve (Y T w) (r-T) y =
        HeatStart.evolve (X S w) (r-S) y - HeatStart.evolve (Y S w) (r-S) y + I T w := by
  intro H
  have eq : H = Stable.timeMarkField γ u (slabTest S T r y) -
      Stable.timeMarkField γ v (slabTest S T r y) := by
    funext p
    have hg : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans a.property.1))
      hx.admissible.1
    simp only [H,Stable.timeMarkField,Pi.sub_apply,← sub_mul,← mul_sub]
    rw [(splitCoefficient hh hb hg hx.admissible.2 k u v p.2.1 p.1 p.2.2.1).2.2.2]
    rfl
  rw [eq]
  exact stableSlab hx hy st hr y

noncomputable def capFactor (α γ b : ℝ) := 1 + ((b^(-1/(1-γ)))^γ)^α

theorem residualPower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 < b)
    (ha : 1 < α) (hg : 0 < γ) (hg' : γ < 1) :
    |x^γ - y^γ - truncatedSlope γ b x y * (x-y)|^α ≤
      capFactor α γ b * min 1 (|x-y|^γ) := by
  let z := |x-y|^γ
  have zp : 0 ≤ z := by unfold z; positivity
  have one : 1 ≤ capFactor α γ b := by unfold capFactor; exact le_add_of_nonneg_right (by positivity)
  have p := (truncatedResidual hx hy hb hg hg').2.2
  have a := Real.rpow_le_rpow (abs_nonneg _) p (zero_le_one.trans ha.le)
  refine a.trans ?_
  split
  next H =>
    by_cases low : z ≤ 1
    · rw [min_eq_right low]
      exact (Real.rpow_le_self_of_le_one zp low ha.le).trans (le_mul_of_one_le_left zp one)
    · rw [min_eq_left (le_of_not_ge low),mul_one]
      have le : |x-y| ≤ max x y := by
        rw [abs_le]
        constructor <;> linarith [le_max_left x y,le_max_right x y]
      refine (Real.rpow_le_rpow zp (Real.rpow_le_rpow (abs_nonneg _)
        (le.trans H.2) hg.le) (zero_le_one.trans ha.le)).trans ?_
      exact le_add_of_nonneg_left zero_le_one
  · rw [Real.zero_rpow (by linarith : α ≠ 0)]
    exact mul_nonneg (zero_le_one.trans one) (le_min zero_le_one zp)

theorem kernelCompare {s t : ℝ} (hs : 0 < s) (st : s ≤ t) (y : ℝ) :
    heatKernel s y ≤ Real.sqrt t / Real.sqrt s * heatKernel t y := by
  have ht := hs.trans_le st
  have le : -(y^2)/(2*s) ≤ -(y^2)/(2*t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left st (sq_nonneg y)]
  simp only [heatKernel,ite_eq_left hs,ite_eq_left ht,Real.sqrt_mul
    (show 0 ≤ 2*Real.pi by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) (by positivity)).trans_eq ?_
  field_simp

noncomputable def kernelFactor (α γ b : ℝ) :=
  2 * (2*heatKernel 4 0)^(α-1) * capFactor α γ b

theorem kernelFactorPos (α γ : ℝ) (hb : 0 < b) : 0 < kernelFactor α γ b := by
  have := heatKernel_pos (by norm_num : (0:ℝ)<4) 0
  unfold kernelFactor capFactor
  positivity

theorem pointClock {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 < b)
    (ha : 1 < α) (hg : 0 < γ) (hg' : γ < 1) (hr : r ∈ Icc (0:ℝ) 1) (z : ℝ) :
    heatKernel (4-2*r) z ^ α * |x^γ-y^γ-truncatedSlope γ b x y*(x-y)|^α ≤
      kernelFactor α γ b * heatKernel 4 z * min 1 (|x-y|^γ) := by
  have ht : 0 < 4-2*r := by linarith [hr.2]
  have ht' := heatKernel_pos ht z
  have h₄ := heatKernel_nonneg 4 z
  have bnd : heatKernel (4-2*r) z ≤ 2*heatKernel 4 z := by
    refine (kernelCompare ht (by linarith [hr.1] : 4-2*r ≤ 4) z).trans
      (mul_le_mul_of_nonneg_right ?_ h₄)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr ht)]
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact ⟨by positivity,by linarith [hr.2]⟩
  have m : heatKernel (4-2*r) z ≤ 2*heatKernel 4 0 :=
    bnd.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero (by norm_num) z) (by norm_num))
  have p := Real.rpow_le_rpow ht'.le m (sub_nonneg.mpr ha.le)
  have q := mul_le_mul bnd p (Real.rpow_nonneg ht'.le _) (mul_nonneg (by norm_num) h₄)
  rw [Real.rpow_sub_one ht'.ne',mul_div_cancel₀ _ ht'.ne'] at q
  refine (mul_le_mul q (residualPower hx hy hb ha hg hg') (by positivity)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (ht'.le.trans m) _))).trans_eq ?_
  unfold kernelFactor
  ring


attribute [local instance] slabTimeProb

noncomputable def slab := slabTime.prod (volume : Measure ℝ)
noncomputable def compactBand (n : ℕ) := {p : ℝ × ℝ | |p.2| ≤ (n:ℝ)}
noncomputable def envelope (C : ℝ) (p : ℝ × ℝ) := C * heatKernel 4 p.2
noncomputable def tail (C : ℝ) (n : ℕ) := ∫ p in (compactBand n)ᶜ, envelope C p ∂slab

theorem compactBandMeasurable (n : ℕ) : MeasurableSet (compactBand n) :=
  measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const

theorem envelopeIntegrable (C : ℝ) : Integrable (envelope C) slab := by
  have i : Integrable (heatKernel 4) := by
    simpa only [zero_sub,heatKernel_neg] using integrable_heatKernel_sub (by norm_num : (0:ℝ) < 4) 0
  exact (measurePreserving_snd (μ := slabTime)).integrable_comp_of_integrable (i.const_mul C)

theorem tailZero {C : ℝ} (hc : 0 ≤ C) : Tendsto (tail C) atTop (𝓝 0) := by
  let t := fun n => (compactBand n)ᶜ.indicator (envelope C)
  have m (n) := (compactBandMeasurable n).compl
  have i := envelopeIntegrable C
  have a (n : ℕ) : ∀ᵐ p ∂slab, ‖t n p‖ ≤ envelope C p := by
    filter_upwards with p
    have h : 0 ≤ envelope C p := mul_nonneg hc (heatKernel_nonneg _ _)
    by_cases e : p ∈ (compactBand n)ᶜ
    · simp only [t,indicator_of_mem e,Real.norm_of_nonneg h,le_refl]
    · simpa only [t,indicator_of_notMem e,norm_zero] using h
  have b : ∀ᵐ p ∂slab, Tendsto (fun n => t n p) atTop (𝓝 ((fun _ => (0:ℝ)) p)) := by
    filter_upwards with p
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop |p.2|)] with n hn
    exact (indicator_of_notMem (notMem_compl_iff.mpr (show p ∈ compactBand n from hn)) _).symm
  have e := tendsto_integral_of_dominated_convergence (envelope C)
    (fun n => (i.indicator (m n)).aestronglyMeasurable) i a b
  unfold tail
  simpa only [t,integral_indicator (m _),integral_zero] using e

noncomputable def intensity (α γ b : ℝ) (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  heatKernel (4-2*p.1) p.2 ^ α *
    |f p ^ γ - g p ^ γ - truncatedSlope γ b (f p) (g p) * (f p - g p)|^α

noncomputable def cappedDifference (γ : ℝ) (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  min 1 (|f p-g p|^γ)

theorem clockEnvelope {f g : ℝ × ℝ → ℝ} (pf : ∀ p, 0 ≤ f p) (pg : ∀ p, 0 ≤ g p)
    (hb : 0 < b) (ha : 1 < α) (hg : 0 < γ) (hg' : γ < 1) :
    ∀ᵐ p ∂slab, 0 ≤ intensity α γ b f g p ∧
      intensity α γ b f g p ≤ envelope (kernelFactor α γ b) p * cappedDifference γ f g p := by
  have e := (Measure.quasiMeasurePreserving_fst (μ := slabTime) (ν := (volume : Measure ℝ))).ae
    (show ∀ᵐ r ∂slabTime, r ∈ Icc 0 1 from ae_restrict_mem measurableSet_Icc)
  filter_upwards [e] with p hp
  exact ⟨mul_nonneg (Real.rpow_nonneg (heatKernel_nonneg _ _) _) (by positivity),
    pointClock (pf p) (pg p) hb ha hg hg' hp p.2⟩

theorem compactIntegrable (n : ℕ) {v : ℝ × ℝ → ℝ} (mv : Measurable v)
    (range : ∀ p, v p ∈ Icc (0:ℝ) 1) :
    Integrable ((compactBand n).indicator v) slab ∧
    (∫ p in compactBand n, v p ∂slab) ≤ slab.real (compactBand n) := by
  have e : compactBand n = (univ : Set ℝ) ×ˢ Icc (-(n:ℝ)) n := by
    ext p
    simp [compactBand,abs_le]
  have finite : slab (compactBand n) ≠ ∞ := by
    rw [e,slab,Measure.prod_prod]
    finiteness
  have finite' : IntegrableOn (fun _ : ℝ × ℝ => (1:ℝ)) (compactBand n) slab :=
    integrableOn_const finite
  have i : IntegrableOn v (compactBand n) slab := by
    refine Integrable.mono' finite' mv.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact (Real.norm_of_nonneg (range p).1).trans_le (range p).2
  refine ⟨i.integrable_indicator (compactBandMeasurable n),?_⟩
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    (integral_mono i finite' fun p => (range p).2)

theorem clockSplit {C : ℝ} (hc : 0 ≤ C) {f v : ℝ × ℝ → ℝ}
    (mf : Measurable f) (mv : Measurable v) (range : ∀ p, v p ∈ Icc (0:ℝ) 1)
    (h : ∀ᵐ p ∂slab, 0 ≤ f p ∧ f p ≤ envelope C p * v p) (n : ℕ) :
    Integrable f slab ∧ 0 ≤ (∫ p, f p ∂slab) ∧ (∫ p, f p ∂slab) ≤ (∫ p, envelope C p ∂slab) ∧
      (∫ p, f p ∂slab) ≤ C * heatKernel 4 0 * (∫ p in compactBand n, v p ∂slab) + tail C n := by
  have i := envelopeIntegrable C
  have e (p) : 0 ≤ envelope C p := mul_nonneg hc (heatKernel_nonneg _ _)
  have up : f ≤ᵐ[slab] envelope C := h.mono fun p hp =>
    hp.2.trans (mul_le_of_le_one_right (e p) (range p).2)
  have fi := i.mono' mf.aestronglyMeasurable
    ((h.and up).mono fun _ hp => (Real.norm_of_nonneg hp.1.1).trans_le hp.2)
  refine ⟨fi,integral_nonneg_of_ae (h.mono fun _ hp => hp.1),integral_mono_ae fi i up,?_⟩
  have m := compactBandMeasurable n
  have j := ((compactIntegrable n mv range).1).const_mul (C*heatKernel 4 0)
  rw [tail,← integral_indicator m,← integral_indicator m.compl,← integral_const_mul,
    ← integral_add j (i.indicator m.compl)]
  apply integral_mono_ae fi (j.add (i.indicator m.compl))
  filter_upwards [h,up] with p hp hq
  change f p ≤ C*heatKernel 4 0 * (compactBand n).indicator v p + (compactBand n)ᶜ.indicator (envelope C) p
  by_cases he : p ∈ compactBand n
  · simp only [indicator_of_mem he,indicator_of_notMem (notMem_compl_iff.mpr he),add_zero]
    exact hp.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero (by norm_num) _) hc) (range p).1)
  · simp only [indicator_of_notMem he,indicator_of_mem (mem_compl he),mul_zero,zero_add]
    exact hq


noncomputable def slabIntegral (f : Ω → ℝ × ℝ → ℝ) (w : Ω) := ∫ p, f w p ∂slab
noncomputable def bandIntegral (v : Ω → ℝ × ℝ → ℝ) (n : ℕ) (w : Ω) :=
  ∫ p in compactBand n, v w p ∂slab

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem conditionedSplit {C : ℝ} (hc : 0 ≤ C) {f v : Ω → ℝ × ℝ → ℝ}
    (mf : Measurable (Function.uncurry f)) (mv : Measurable (Function.uncurry v))
    (range : ∀ w p, v w p ∈ Icc (0:ℝ) 1)
    (h : ∀ w, ∀ᵐ p ∂slab, 0 ≤ f w p ∧ f w p ≤ envelope C p * v w p)
    (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ w ∂P, 0 ≤ P[slabIntegral f | F t] w ∧
      P[slabIntegral f | F t] w ≤ (∫ p, envelope C p ∂slab) ∧
      P[slabIntegral f | F t] w ≤
        C*heatKernel 4 0 * P[bandIntegral v n | F t] w + tail C n := by
  have : SFinite slab := by unfold slab; infer_instance
  have sec (w) : Measurable (f w) := mf.comp ((measurable_const (a := w)).prodMk measurable_id)
  have sev (w) : Measurable (v w) := mv.comp ((measurable_const (a := w)).prodMk measurable_id)
  have a (w) := clockSplit hc (sec w) (sev w) (range w) (h w) n
  let M := ∫ p, envelope C p ∂slab
  have i : Integrable (slabIntegral f) P :=
    (integrable_const M).mono' (mf.stronglyMeasurable.integral_prod_right'
      (ν := slab)).aestronglyMeasurable (ae_of_all _ fun w =>
        (Real.norm_of_nonneg (a w).2.1).trans_le (a w).2.2.1)
  have j : Integrable (bandIntegral v n) P := by
    refine (integrable_const (slab.real (compactBand n))).mono'
      (mv.stronglyMeasurable.integral_prod_right'
        (ν := slab.restrict (compactBand n))).aestronglyMeasurable ?_
    filter_upwards with w
    exact (Real.norm_of_nonneg (integral_nonneg fun p => (range w p).1)).trans_le
      (compactIntegrable n (sev w) (range w)).2
  let A := C*heatKernel 4 0
  have q : 0 ≤ᵐ[P] slabIntegral f := ae_of_all _ fun w => (a w).2.1
  have r : slabIntegral f ≤ᵐ[P] fun _ => M := ae_of_all _ fun w => (a w).2.2.1
  have i' := j.smul A
  have j' : Integrable (fun _ : Ω => tail C n) P := integrable_const _
  have le : slabIntegral f ≤ᵐ[P] A • bandIntegral v n + (fun _ => tail C n) :=
    ae_of_all _ fun w => (a w).2.2.2
  filter_upwards [condExp_nonneg (m := F t) q,condExp_mono (m := F t) i (integrable_const M) r,
    condExp_mono (m := F t) i (i'.add j') le,condExp_add i' j' (F t),
    condExp_smul (μ := P) A (bandIntegral v n) (F t)] with w p u z e d
  rw [condExp_const (F.le t)] at u
  rw [e,Pi.add_apply,d,condExp_const (F.le t)] at z
  exact ⟨p,u,z⟩

noncomputable def zoomHeight (u : Paths.Field Ω) (h k s x : ℝ) (w : Ω) (q : ℝ × ℝ) :=
  height h k u (s+h*q.1).toNNReal w (x+Real.sqrt h*q.2)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem zoomHeightMeasurable (pu : Paths.PredictableField F.predictable u) (h k s x : ℝ) :
    Measurable (Function.uncurry (zoomHeight u h k s x)) := by
  have m : Measurable (fun p : Ω × ℝ × ℝ =>
      (((s+h*p.2.1).toNNReal,p.1),x+Real.sqrt h*p.2.2)) := by fun_prop
  exact (measurable_const (a := h^(-k))).mul ((ambientField pu).comp m)

noncomputable def conditionalClock (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (u v : Paths.Field Ω) (α γ b k h s x : ℝ) :=
  P[slabIntegral (fun w =>
    intensity α γ b (zoomHeight u h k s x w) (zoomHeight v h k s x w)) | F (s-400*h).toNNReal]

noncomputable def compactMoment (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (u v : Paths.Field Ω) (γ k h s x : ℝ) (n : ℕ) :=
  P[bandIntegral (fun w =>
    cappedDifference γ (zoomHeight u h k s x w) (zoomHeight v h k s x w)) n | F (s-400*h).toNNReal]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem residualClockBound (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (hb : 0 < b)
    (ha : 1 < α) (hg : 0 < γ) (hg' : γ < 1) (hh : 0 < h) (k s x : ℝ) (n : ℕ) :
    let C := kernelFactor α γ b
    let R := conditionalClock P F u v α γ b k h s x
    ∀ᵐ w ∂P, 0 ≤ R w ∧ R w ≤ (∫ p, envelope C p ∂slab) ∧
      R w ≤ C*heatKernel 4 0 * compactMoment P F u v γ k h s x n w + tail C n := by
  let f := zoomHeight u h k s x
  let g := zoomHeight v h k s x
  have i : Measurable (Function.uncurry f) := zoomHeightMeasurable pu h k s x
  have j : Measurable (Function.uncurry g) := zoomHeightMeasurable pv h k s x
  have a : Measurable (fun p : Ω × ℝ × ℝ => heatKernel (4-2*p.2.1) p.2.2) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    · fun_prop
    · exact measurable_const
  have d := (i.pow_const γ).sub (j.pow_const γ)
  have z := (measurable_const (a := b)).min (d.div (i.sub j))
  refine conditionedSplit (F := F) (kernelFactorPos α γ hb).le
    (f := fun w => intensity α γ b (f w) (g w))
    (v := fun w => cappedDifference γ (f w) (g w))
    ((a.pow_const α).mul
      ((continuous_abs.measurable.comp (d.sub (z.mul (i.sub j)))).pow_const α))
    (measurable_const.min ((continuous_abs.measurable.comp (i.sub j)).pow_const γ))
    (fun w p => ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩) ?_ n (s-400*h).toNNReal
  intro w
  exact clockEnvelope (fun p => by unfold f zoomHeight height; positivity)
    (fun p => by unfold g zoomHeight height; positivity) hb ha hg hg'


noncomputable def inBox (L : ℝ) (ν : FiniteMeasure ℝ) : Prop :=
  1/L ≤ (∫ y, heatKernel 1 y ∂(ν : Measure ℝ)) ∧
    (∫ y, heatKernel (256*402) y ∂(ν : Measure ℝ)) ≤ L

noncomputable def floorWeight (L : ℝ) :=
  ((1/L)/Real.sqrt (256*402))^(1/4:ℝ) * (1 + Real.sqrt (256*402)*L)^(-8:ℝ)

theorem wideNonneg (ν : FiniteMeasure ℝ) (D : ℝ) : 0 ≤ wide D ν := by
  have a : 0 ≤ ∫ y, heatKernel D y ∂(ν : Measure ℝ) := integral_nonneg fun _ => heatKernel_nonneg _ _
  have z : 0 ≤ ∫ y, heatKernel 1 y ∂(ν : Measure ℝ) := integral_nonneg fun _ => heatKernel_nonneg _ _
  unfold wide
  positivity

theorem floorWeightPositive {L : ℝ} (hL : 0 < L) : 0 < floorWeight L := by
  unfold floorWeight
  positivity

theorem floorWeightBound {ν : FiniteMeasure ℝ} {L : ℝ} (hL : 0 < L) (e : inBox L ν) :
    floorWeight L ≤ wide (256*402) ν := by
  let D : ℝ := 256*402
  let Y := ∫ y, heatKernel D y ∂(ν : Measure ℝ)
  let Z := ∫ y, heatKernel 1 y ∂(ν : Measure ℝ)
  have hd : 0 < D := by unfold D; norm_num
  have p := Real.sqrt_pos.mpr hd
  have z : 0 ≤ Z := integral_nonneg fun _ => heatKernel_nonneg _ _
  have i : Integrable (heatKernel D) (ν : Measure ℝ) := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable ν hd 0
  have bound : Z ≤ Real.sqrt D * Y := by
    unfold Y Z
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => heatKernel_nonneg _ _)
      (i.const_mul _) (ae_of_all _ fun y => ?_)
    simpa only [Real.sqrt_one,div_one] using
      kernelCompare zero_lt_one (by unfold D; norm_num : 1 ≤ D) y
  have lower : (1/L)/Real.sqrt D ≤ Y := (div_le_iff₀' p).mpr (e.1.trans bound)
  have upper : Z ≤ Real.sqrt D * L := bound.trans (mul_le_mul_of_nonneg_left e.2 p.le)
  have py : 0 ≤ Y := integral_nonneg fun _ => heatKernel_nonneg _ _
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) lower (by norm_num))
    (Real.rpow_le_rpow_of_nonpos (show 0 < 1+Z by positivity)
      (add_le_add_right upper 1) (by norm_num))
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg py _)

noncomputable def startState (X : Paths.Process Ω) (k h s x : ℝ) (w : Ω) :=
  zoomState (X (s-400*h).toNNReal w) h k x

noncomputable def bothBoxes (L : ℝ) (X Y : Paths.Process Ω) (k h s x : ℝ) (w : Ω) :=
  inBox L (startState X k h s x w) ∧ inBox L (startState Y k h s x w)

omit m in
theorem startWeights {L : ℝ} (hL : 0 < L) (X Y : Paths.Process Ω) (k h s x : ℝ) (w : Ω) :
    let V := startWeight X k h s x w + startWeight Y k h s x w
    0 ≤ V ∧ (bothBoxes L X Y k h s x w → floorWeight L ≤ V) := by
  rw [startWeight_eq,startWeight_eq]
  exact ⟨add_nonneg (wideNonneg _ _) (wideNonneg _ _),fun h =>
    (floorWeightBound hL h.1).trans (le_add_of_nonneg_right (wideNonneg _ _))⟩

theorem linearThreshold {C A M V ε : ℝ} (hc : 0 < C) (ha : 0 < A)
    (hm : 0 ≤ M) (hv : 0 < V) (he : 0 < ε) (hp : 0 < α) :
    ∃ (n : ℕ) (η : ℝ), 0 < η ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ R D W e z : ℝ, 0 ≤ R → R ≤ M → 0 ≤ D → V ≤ W → e ≤ A * R^(1/α) →
        R ≤ C*heatKernel 4 0*z + tail C n → (D ≤ δ → z ≤ η) →
        e ≤ ε*W + K*D := by
  let T := (ε*V/A)^α
  have t : 0 < T := by unfold T; positivity
  obtain ⟨n,hn⟩ := ((tailZero hc.le).eventually (gt_mem_nhds (half_pos t))).exists
  have c := mul_pos hc (heatKernel_pos (by norm_num : (0:ℝ)<4) 0)
  refine ⟨n,(T/2)/(C*heatKernel 4 0),div_pos (half_pos t) c,?_⟩
  intro δ hδ
  let K := (A * M^(1/α))/δ
  have k : 0 ≤ K := by unfold K; positivity
  refine ⟨K,k,?_⟩
  intro R D W e z pr ur pd lw b split compact
  rcases le_total D δ with h|h
  · have p := (le_div_iff₀' c).mp (compact h)
    have sm : R ≤ T := by linarith
    have q := Real.rpow_le_rpow pr sm (show (0:ℝ) ≤ 1/α by positivity)
    unfold T at q
    rw [one_div,Real.rpow_rpow_inv (by positivity) hp.ne',← one_div] at q
    exact (b.trans ((le_div_iff₀' ha).mp q)).trans
      ((mul_le_mul_of_nonneg_left lw he.le).trans (le_add_of_nonneg_right (mul_nonneg k pd)))
  · have e' := b.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow pr ur (show 0 ≤ 1/α by positivity)) ha.le)
    have top : A*M^(1/α) = K*δ := (div_mul_cancel₀ _ hδ.ne').symm
    exact (e'.trans_eq top).trans ((mul_le_mul_of_nonneg_left h k).trans
      (le_add_of_nonneg_left (mul_nonneg he.le (hv.le.trans lw))))


variable {Φ : FiniteMeasure ℝ → ℝ} {ρ : ℝ}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem lossPositive (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (rx : restartInput P F Φ X k ρ) (ry : restartInput P F Φ Y k ρ)
    (wx : weightFamily P X k ρ) (wy : weightFamily P Y k ρ)
    {s : ℝ} (hh : 0 < h) (hs : 400*h < s) (x : ℝ) :
    0 ≤ᵐ[P] zoomLoss P F Φ X Y k ρ h (s+2*h) x := by
  let t := s+2*h
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨_,_,w⟩ := wx t (t+1) 128 ht (by linarith) le_rfl
  obtain ⟨_,_,z⟩ := wy t (t+1) 128 ht (by linarith) le_rfl
  have hl : t ∈ Icc t (t+1) := ⟨le_rfl, by linarith⟩
  have le : 402*h ≤ t := by unfold t; linarith
  have le' : h ≤ t := by linarith
  have h₀ : 0 < 402*h := by positivity
  exact (zoomDefect (observeBound px mΦ dom w hl hh le' x).1
      (observeBound py mΦ dom z hl hh le' x).1
      (observeBound px mΦ dom w hl h₀ le x).1 (observeBound py mΦ dom z hl h₀ le x).1
      (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)
      (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)
      (t-402*h).toNNReal hh (rx _ _ x hh le) (ry _ _ x hh le)).2.1

/-- This is the still-open consequence of weighted linear comparison. -/
noncomputable def clockInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (u v : Paths.Field Ω) (α γ b k : ℝ) (E : ℕ → ℝ → ℝ → Ω → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x,
    ∀ᵐ w ∂P, max (E n s x w) 0 ≤
      A * conditionalClock P F u v α γ b k (scale n) s x w ^ (1/α)

/-- The remaining off-box bound needs just the small individual weight,
without a loss term or any condition on the other start. -/
noncomputable def offInput (P : Measure Ω) (X : Paths.Process Ω) (k : ℝ)
    (E : ℕ → ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ n,
    ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
      ¬ inBox L (startState X k (scale n) s x w) →
      max (E n s x w) 0 ≤ ε * startWeight X k (scale n) s x w

/-- Uniform compact truncation estimate after conditional restart.
Its proof from the same-noise rigidity principle remains open. -/
noncomputable def rigidityInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (γ k ρ : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ m : ℕ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n,
    ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
      bothBoxes L X Y k (scale n) s x w →
      zoomLoss P F Φ X Y k ρ (scale n) (s+2*scale n) x w ≤ δ →
      compactMoment P F u v γ k (scale n) s x m w ≤ η

theorem boxMono {L M : ℝ} (hL : 0 < L) (h : L ≤ M) {ν : FiniteMeasure ℝ} (e : inBox L ν) :
    inBox M ν := ⟨(one_div_le_one_div_of_le hL h).trans e.1,e.2.trans h⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem localFromClock (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (ha : 1 < α) (hg : 1/α ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (rx : restartInput P F Φ X k ρ) (ry : restartInput P F Φ Y k ρ)
    (wx : weightFamily P X k ρ) (wy : weightFamily P Y k ρ)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (clk : clockInput P F u v α γ b k E)
    (offX : offInput P X k E) (offY : offInput P Y k E)
    (rigid : rigidityInput P F Φ X Y u v γ k ρ) : localInput P F Φ X Y k ρ E := by
  intro ε he
  obtain ⟨A,hA,ca⟩ := clk
  obtain ⟨L1,p1,o1⟩ := offX ε he
  obtain ⟨L2,p2,o2⟩ := offY ε he
  let L := max L1 L2
  have hL : 0 < L := p1.trans_le (le_max_left _ _)
  have hα := zero_lt_one.trans ha
  have hγ := (one_div_pos.mpr hα).trans_le hg
  let C := kernelFactor α γ b
  have hc : 0 < C := kernelFactorPos α γ hb
  have m : 0 ≤ ∫ p, envelope C p ∂slab :=
    integral_nonneg fun p => mul_nonneg hc.le (heatKernel_nonneg _ _)
  obtain ⟨R,η,pη,small⟩ := linearThreshold hc hA m (floorWeightPositive hL) he hα
  obtain ⟨δ,pδ,comp⟩ := rigid L hL R η pη
  obtain ⟨K,hK,bound⟩ := small δ pδ
  refine ⟨K,fun n => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ca n,o1 n,o2 n,comp n] with s hs c f g r
  filter_upwards [c,f,g,r] with x cx fx gx tx
  filter_upwards [cx,fx,gx,tx,lossPositive px py mΦ dom rx ry wx wy (scalePos n) hs x,
    residualClockBound (P := P) px.predictable py.predictable hb ha hγ hg'
      (scalePos n) k s x R] with w cw fw gw tw pd ct
  let d := zoomLoss P F Φ X Y k ρ (scale n) (s+2*scale n) x w
  let V := startWeight X k (scale n) s x w + startWeight Y k (scale n) s x w
  change 0 ≤ d at pd
  by_cases hit : bothBoxes L X Y k (scale n) s x w
  · exact bound _ d V _ _ ct.1 ct.2.1 pd ((startWeights hL X Y _ _ _ _ _).2 hit)
      cw ct.2.2 (tw hit)
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hK pd))
    by_cases left : inBox L1 (startState X k (scale n) s x w)
    · have miss : ¬ inBox L2 (startState Y k (scale n) s x w) :=
        fun e => hit ⟨boxMono p1 (le_max_left _ _) left,boxMono p2 (le_max_right _ _) e⟩
      refine (gw miss).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) he.le)
      rw [startWeight_eq]
      exact wideNonneg _ _
    · refine (fw left).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) he.le)
      rw [startWeight_eq]
      exact wideNonneg _ _

end CriticalGeometry
