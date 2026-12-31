import QuarterCut

/- A heat restart calculation at deterministic times. The first and
higher conditional heat estimates are explicit stochastic inputs. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

noncomputable def shiftHigh := peak 1 * Real.exp 1 / peak 128
noncomputable def shiftLow := peak 1 * Real.exp 2 / peak 128

theorem shiftHighPos : 0 < shiftHigh := by unfold shiftHigh peak; positivity
theorem shiftLowPos : 0 < shiftLow := by unfold shiftLow peak; positivity

theorem shiftedUpper {t y : ℝ} (ht : t ∈ Icc (1:ℝ) 65) (hy : y ∈ Icc (-1:ℝ) 1) (z : ℝ) :
    heatKernel t (y-z) ≤ shiftHigh * heatKernel 128 z := by
  have pt := zero_lt_one.trans_le ht.1
  have py : y^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]
  have p : peak t ≤ peak 1 := by
    unfold peak
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left ht.1 (by positivity)))
  have q : -((y-z)^2)/(2*t) ≤ 1 + -(z^2)/(2*128) := by
    refine le_trans (b := -((y-z)^2)/130) ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg (sq_nonneg (y-z)) (sub_nonneg.mpr ht.2)]
    nlinarith [sq_nonneg (63*z-128*y)]
  rw [heatKernel,ite_eq_left pt,heatKernel,ite_eq_left (show (0:ℝ) < 128 by norm_num)]
  refine (mul_le_mul p (Real.exp_le_exp.mpr q) (Real.exp_pos _).le
    (by unfold peak; positivity)).trans_eq ?_
  change peak 1 * _ = shiftHigh * (peak 128 * _)
  rw [Real.exp_add]
  have a : 0 < peak 128 := by unfold peak; positivity
  unfold shiftHigh
  field_simp

theorem shiftedSquare {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) (z : ℝ) :
    heatKernel 1 z ^ 2 ≤ shiftLow * heatKernel 1 (y-z) * heatKernel 128 z := by
  have py : y^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]
  have q : -(z^2)/(2*1) + -(z^2)/(2*1) ≤
      2 + -((y-z)^2)/(2*1) + -(z^2)/(2*128) := by
    nlinarith [sq_nonneg (127*z+128*y)]
  rw [heatKernel,ite_eq_left zero_lt_one,heatKernel,ite_eq_left zero_lt_one,
    heatKernel,ite_eq_left (show (0:ℝ) < 128 by norm_num),mul_pow,sq (Real.exp _),← Real.exp_add]
  change peak 1 ^ 2 * _ ≤ shiftLow * (peak 1 * _) * (peak 128 * _)
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr q) (sq_nonneg (peak 1))).trans_eq ?_
  rw [Real.exp_add,Real.exp_add]
  have a : 0 < peak 128 := by unfold peak; positivity
  unfold shiftLow
  field_simp

theorem shiftedLower {M y : ℝ} (hm : 0 < M) (hy : y ∈ Icc (-1:ℝ) 1) (z : ℝ) :
    2 * heatKernel 1 z ≤
      (shiftLow * M^2) * heatKernel 1 (y-z) + (M^2)⁻¹ * heatKernel 128 z := by
  have a := shiftLowPos
  have h := shiftedSquare hy z
  let u := (shiftLow * M^2) * heatKernel 1 (y-z)
  let v := (M^2)⁻¹ * heatKernel 128 z
  have eq : u*v = shiftLow * heatKernel 1 (y-z) * heatKernel 128 z := by
    unfold u v
    field_simp
  have pu : 0 ≤ u := mul_nonneg (by positivity) (heatKernel_nonneg _ _)
  have pv : 0 ≤ v := mul_nonneg (by positivity) (heatKernel_nonneg _ _)
  change _ ≤ u+v
  exact (sq_le_sq₀ (mul_nonneg (by norm_num) (heatKernel_nonneg _ _)) (add_nonneg pu pv)).mp
    (by nlinarith [sq_nonneg (u-v)])

theorem heatBoxUpper {ν : FiniteMeasure ℝ} {M y t : ℝ} (b : hitBox M ν)
    (ht : t ∈ Icc (1:ℝ) 65) (hy : y ∈ Icc (-1:ℝ) 1) :
    HeatStart.evolve ν t y ≤ shiftHigh * M := by
  have i : Integrable (heatKernel 128) (ν : Measure ℝ) := by
    simpa only [zero_sub,heatKernel_neg] using
      HeatStart.slice_integrable ν (show (0:ℝ) < 128 by norm_num) 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b.2 shiftHighPos.le)
  rw [heatMoment,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (i.const_mul _) (ae_of_all _ (shiftedUpper ht hy))

theorem heatBoxLower {ν : FiniteMeasure ℝ} {M y : ℝ} (hm : 0 < M) (b : hitBox M ν)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    M⁻¹ / (shiftLow*M^2) ≤ HeatStart.evolve ν 1 y := by
  have i : Integrable (heatKernel 1) (ν : Measure ℝ) := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable ν zero_lt_one 0
  have j : Integrable (heatKernel 128) (ν : Measure ℝ) := by
    simpa only [zero_sub,heatKernel_neg] using
      HeatStart.slice_integrable ν (show (0:ℝ) < 128 by norm_num) 0
  have a := (HeatStart.slice_integrable ν zero_lt_one y).const_mul (shiftLow*M^2)
  have p := integral_mono (i.const_mul (2:ℝ)) (a.add (j.const_mul (M^2)⁻¹))
    (shiftedLower hm hy)
  rw [integral_add' a (j.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at p
  have q := mul_le_mul_of_nonneg_left b.2 (by positivity : 0 ≤ (M^2)⁻¹)
  rw [show (M^2)⁻¹ * M = M⁻¹ by field_simp] at q
  have l := b.1
  have pos := shiftLowPos
  rw [div_le_iff₀' (by positivity)]
  unfold heatMoment at l q
  unfold HeatStart.evolve
  linarith


variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α γ β k ρ T A B C D M q s x y : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {Φ H : FiniteMeasure ℝ → ℝ} {E : Set Ω}

/-- The heat martingale identity at a deterministic time strictly before
its pole. It includes a possible restart from the original initial measure. -/
noncomputable def backwardHeat (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) : Prop :=
  ∀ a d r z : ℝ, 0 ≤ a → 0 < d → 0 < r →
    let f := fun w => HeatStart.evolve (X (a+d).toNNReal w) r z
    Integrable f P ∧ P[f | F a.toNNReal] =ᵐ[P] fun w =>
      HeatStart.evolve (X a.toNNReal w) (d+r) z

/-- One conditional moment strictly below α at the fixed lag ratio 3:1.
This is an unresolved input in physical units for the heat evolution. -/
noncomputable def backwardPower (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (k q B : ℝ) : Prop :=
  ∀ a h z : ℝ, 0 ≤ a → 0 < h →
    let f := fun w => (h^(-k) * HeatStart.evolve (X (a+3*h).toNNReal w) h z)^q
    Integrable f P ∧ ∀ᵐ w ∂P, P[f | F a.toNNReal] w ≤
      B * (1 + ((4*h)^(-k) * HeatStart.evolve (X a.toNNReal w) (4*h) z)^q)

noncomputable def initialZoom (X : Paths.Process Ω) (k T s x : ℝ) (w : Ω) :=
  zoomState (X (T-s).toNNReal w) s k x

omit m in
theorem heatZoomAt (X : Paths.Process Ω) (T x y k : ℝ) (hs : 0 < s) (hd : 0 < D)
    (w : Ω) : HeatStart.evolve (initialZoom X k T s x w) D y =
      s^(-k) * HeatStart.evolve (X (T-s).toNNReal w) (s*D) (boxPoint x s y) :=
  heatZoom _ hs hd _ _ _

omit m in
theorem quarterKernel (X : Paths.Process Ω) (T x y k : ℝ) (hs : 0 < s) (hd : 0 < D)
    (w : Ω) : heatMoment (quarterState X k T s x y w) D = (s*(1/4))^(-k) *
      HeatStart.evolve (X (T-s*(1/4)).toNNReal w) (s*(1/4)*D) (boxPoint x s y) := by
  have h := heatZoom (X (T-s*(1/4)).toNNReal w) (by positivity : 0 < s*(1/4:ℝ)) hd
    k (boxPoint x s y) 0
  simp only [zero_sub,heatKernel_neg,mul_zero,add_zero] at h
  exact h

theorem quarterMeanLaw (mean : backwardHeat P F X) (hs : 0 < s) (st : s ≤ T)
    (hd : 0 < D) (x y k : ℝ) :
    let f := fun w => heatMoment (quarterState X k T s x y w) D
    Integrable f P ∧ P[f | F (T-s).toNNReal] =ᵐ[P]
      fun w => 4^k * HeatStart.evolve (initialZoom X k T s x w) ((3+D)/4) y := by
  obtain ⟨i,e⟩ := mean (T-s) (3*(s*(1/4))) (s*(1/4)*D) (boxPoint x s y)
    (sub_nonneg.mpr st) (by positivity) (by positivity)
  rw [show T-s+3*(s*(1/4)) = T-s*(1/4) by ring] at i e
  dsimp only
  simp_rw [quarterKernel X T x y k hs hd]
  refine ⟨i.const_mul _,(condExp_smul ((s*(1/4))^(-k))
    (fun w => HeatStart.evolve (X (T-s*(1/4)).toNNReal w) (s*(1/4)*D) (boxPoint x s y))
    (F (T-s).toNNReal)).trans ?_⟩
  filter_upwards [e] with w hw
  simp only [Pi.smul_apply,smul_eq_mul,hw]
  rw [heatZoomAt X T x y k hs (by positivity : 0 < (3+D)/4),
    show 3*(s*(1/4))+s*(1/4)*D = s*((3+D)/4) by ring,
    Real.mul_rpow hs.le (by norm_num : (0:ℝ) ≤ 1/4),
    Real.div_rpow zero_le_one (by norm_num : (0:ℝ) ≤ 4),Real.one_rpow,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),div_inv_eq_mul,one_mul]
  ring

theorem quarterPowerLaw (power : backwardPower P F X k q B)
    (hs : 0 < s) (st : s ≤ T) (x y : ℝ) :
    let f := fun w => heatMoment (quarterState X k T s x y w) 1 ^ q
    Integrable f P ∧ ∀ᵐ w ∂P, P[f | F (T-s).toNNReal] w ≤
      B * (1 + HeatStart.evolve (initialZoom X k T s x w) 1 y ^ q) := by
  have h := power (T-s) (s*(1/4)) (boxPoint x s y) (sub_nonneg.mpr st) (by positivity)
  rw [show T-s+3*(s*(1/4)) = T-s*(1/4) by ring,show 4*(s*(1/4)) = s by ring] at h
  dsimp only
  simp_rw [quarterKernel X T x y k hs zero_lt_one,heatZoomAt X T x y k hs zero_lt_one,mul_one]
  exact h


variable [IsProbabilityMeasure P]

theorem testUpper {t : ℝ≥0} {f : Ω → ℝ} (i : Integrable f P)
    (ms : MeasurableSet[F t] E) (h : ∀ᵐ w ∂P, w ∈ E → P[f | F t] w ≤ B) :
    (∫ w in E, f w ∂P) ≤ B * P.real E := by
  rw [← setIntegral_condExp (F.le t) i ms,mul_comm,← smul_eq_mul,← setIntegral_const]
  exact integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
    ((ae_restrict_iff' (F.le t _ ms)).mpr h)

theorem testLower {t : ℝ≥0} {f : Ω → ℝ} (i : Integrable f P)
    (ms : MeasurableSet[F t] E) (h : ∀ᵐ w ∂P, w ∈ E → B ≤ P[f | F t] w) :
    B * P.real E ≤ (∫ w in E, f w ∂P) := by
  rw [← setIntegral_condExp (F.le t) i ms,mul_comm,← smul_eq_mul,← setIntegral_const]
  exact integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
    ((ae_restrict_iff' (F.le t _ ms)).mpr h)

theorem quarterFromHeat (mean : backwardHeat P F X) (power : backwardPower P F X k q B)
    (hB : 0 ≤ B) (hq : 1 < q) (ht : 0 < T) (hm : 0 < M) (hb : 0 < β) (hb' : β < 1) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ quarterInput P F X k T β M a D q := by
  have p := shiftHighPos
  have l := shiftLowPos
  let d := B * (1 + (shiftHigh * M)^q)
  let D := 4^k * (shiftHigh * M) + d
  have dn : 0 ≤ d := by unfold d; positivity
  refine ⟨4^k * (M⁻¹ / (shiftLow*M^2)),D,by positivity,by unfold D; positivity,?_⟩
  intro j x s
  have hs : 0 < s := by unfold s; positivity
  have st : s ≤ T := mul_le_of_le_one_right ht.le (pow_le_one₀ hb.le hb'.le)
  intro y hy E ms sub
  have box (w) (hw : w ∈ E) : hitBox M (initialZoom X k T s x w) := sub hw
  obtain ⟨iz,ez⟩ := quarterMeanLaw mean hs st zero_lt_one x y k
  obtain ⟨iq,eq⟩ := quarterPowerLaw power hs st x y
  refine ⟨iz.integrableOn,testLower iz ms ?_,iq.integrableOn,testUpper iq ms ?_,fun R hR => ?_⟩
  · filter_upwards [ez] with w e h
    rw [e,show (3+(1:ℝ))/4 = 1 by norm_num]
    exact mul_le_mul_of_nonneg_left (heatBoxLower hm (box w h) hy) (by positivity)
  · filter_upwards [eq] with w e h
    have upper := heatBoxUpper (box w h) (by norm_num : (1:ℝ) ∈ Icc (1:ℝ) 65) hy
    refine e.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow (HeatStart.nonneg _ _ _) upper (by linarith : 0 ≤ q))) hB).trans ?_)
    exact le_add_of_nonneg_left (by positivity)
  · have pos : 0 < R := by
      simp only [mem_insert_iff,mem_singleton_iff] at hR
      rcases hR with rfl|rfl <;> norm_num
    have r : (3+R)/4 ∈ Icc (1:ℝ) 65 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hR
      rcases hR with rfl|rfl <;> norm_num
    obtain ⟨i,e⟩ := quarterMeanLaw mean hs st pos x y k
    refine ⟨i.integrableOn,testUpper i ms ?_⟩
    filter_upwards [e] with w ew h
    rw [ew]
    exact (mul_le_mul_of_nonneg_left (heatBoxUpper (box w h) r hy)
      (by positivity : 0 ≤ (4:ℝ)^k)).trans (le_add_of_nonneg_right dn)

/-- Fixed-time dimension from the common spectral and heat restart data.
All open inputs refer to the original path and filtration. -/
theorem fixedFromHeat (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (he : hitEstimates H C) (hb : 0 < β) (hb' : β < 1)
    (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d) (low : positiveBoxes Φ)
    (step : powerSteps P F X (SHEClosed.Joint.scaling α γ) ρ T A)
    (half : halfInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (cov : covarianceInput P F Φ X (SHEClosed.Joint.scaling α γ) T)
    (drift : driftInput P F X (SHEClosed.Joint.scaling α γ) T β M)
    (hm : 0 < M) (hB : 0 ≤ B) (hq : 1 < q)
    (mean : backwardHeat P F X)
    (power : backwardPower P F X (SHEClosed.Joint.scaling α γ) q B)
    (geometry : ∀ v : Ω → ℝ → ℝ≥0,
      Measurable (fun z : Ω × ℝ => v z.1 z.2) → (∀ o, Continuous (v o)) →
      (∀ᵐ o ∂P, (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure (v o)) →
      hitLaw P F H X (SHEClosed.Joint.scaling α γ) ht
        (fun w => frontier {y | (v w y : ℝ) = 0})) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  obtain ⟨a,D,ha,hD,cut⟩ := quarterFromHeat mean power hB hq ht hm hb hb'
  exact fixedFromQuarter (γ := γ) path mΦ dom ht hr hr' he hb hb' ratio low step half cov
    drift ha hD hq cut geometry

end CriticalGeometry
