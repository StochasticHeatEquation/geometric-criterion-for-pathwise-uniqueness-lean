import SpliceBounds

/- A deterministic-time coupling criterion for the dimension argument.
Only the finite-dimensional law for the chosen times and centres is
used. There is no joint conditional version over space or time. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

theorem scaleWide (ν : FiniteMeasure ℝ) {t : ℝ} (ht : t ∈ Icc (64:ℝ) 256) :
    heatMoment ν t ≤ 4*heatMoment ν 256 := by
  have p : 0 < t := by linarith [ht.1]
  have i : Integrable (heatKernel 256) (ν : Measure ℝ) := by
    simpa only [zero_sub,heatKernel_neg] using
      HeatStart.slice_integrable ν (show (0:ℝ)<256 by norm_num) 0
  rw [heatMoment,heatMoment,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (i.const_mul _) (ae_of_all _ fun y => ?_)
  have q : peak t ≤ 4*peak 256 := by
    unfold peak
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le]
  have e : -(y^2)/(2*t) ≤ -(y^2)/(2*256) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg y)]
  change heatKernel t y ≤ 4*heatKernel 256 y
  rw [heatKernel,ite_eq_left p,heatKernel,ite_eq_left (show (0:ℝ)<256 by norm_num),← mul_assoc]
  exact mul_le_mul q (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (by positivity)

theorem spectralSquareStrong (ν : FiniteMeasure ℝ) : wide 128 ν ^ 2 ≤ 2*strongWeight ν := by
  let w := heatMoment ν 256
  let y := heatMoment ν 128
  let z := 1+heatMoment ν 1
  have hw : 0 ≤ w := heatMomentNonneg _ _
  have hy : 0 ≤ y := heatMomentNonneg _ _
  have hz : 1 ≤ z := le_add_of_nonneg_right (heatMomentNonneg _ _)
  have pz := zero_lt_one.trans_le hz
  change (y^(1/4:ℝ)*z^(-8:ℝ))^2 ≤ 2*(w^(1/2:ℝ)*z^(-16:ℝ))
  rw [mul_pow,← Real.rpow_mul_natCast hy,← Real.rpow_mul_natCast pz.le,
    show (1/4:ℝ)*((2:ℕ):ℝ) = 1/2 by norm_num,
    show (-8:ℝ)*((2:ℕ):ℝ) = -16 by norm_num,← mul_assoc,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) (by positivity)
  rw [mul_pow,Real.sq_sqrt hw,show (2:ℝ)^2 = 4 by norm_num]
  exact scaleWide ν (by norm_num)

variable {S : Type*} [MeasurableSpace S] {Q : Measure S} {A A' B B' : S → FiniteMeasure ℝ}
    {C M c θ R h k : ℝ} {ν ξ : FiniteMeasure ℝ} {Φ : FiniteMeasure ℝ → ℝ}

theorem replica {f : FiniteMeasure ℝ → ℝ} (m : Measurable f) (ma : Measurable A)
    (ma' : Measurable A') (eq : Q.map A' = Q.map A) (i : Integrable (fun w => f (A w)) Q) :
    Integrable (fun w => f (A' w)) Q ∧ (∫ w, f (A' w) ∂Q) = ∫ w, f (A w) ∂Q := by
  constructor
  · apply (integrable_map_measure m.aestronglyMeasurable ma'.aemeasurable).mp
    rw [eq]
    exact (integrable_map_measure m.aestronglyMeasurable ma.aemeasurable).mpr i
  rw [← integral_map ma'.aemeasurable m.aestronglyMeasurable,eq,
    integral_map ma.aemeasurable m.aestronglyMeasurable]

noncomputable def spliceSize (M k : ℝ) := 1+2*M+8*(2:ℝ)^k

/-- Single-particle square and heat data plus the weighted cost of replacing
that particle. The spectral square is with respect to the original V². -/
noncomputable def spliceRaw (Q : Measure S) (Φ : FiniteMeasure ℝ → ℝ) (ν : FiniteMeasure ℝ)
    (A A' : S → FiniteMeasure ℝ) (M c R Y : ℝ) : Prop :=
  Integrable (fun w => Φ (A w)^2) Q ∧ (∫ w, Φ (A w)^2 ∂Q) ≤ M*wide 128 ν ^ 2 ∧
  Integrable (fun w => heatMoment (A w) 128) Q ∧
  (∫ w, heatMoment (A w) 128 ∂Q) = Y ∧
  Integrable (fun w => spliceCost (A w) (A' w)) Q ∧
  (∫ w, spliceCost (A w) (A' w) ∂Q) ≤ M*Real.exp (-(c*R))*heatMoment ν 256

theorem spliceSideOfRaw [IsProbabilityMeasure Q] (hm : 0 ≤ M) (mΦ : Measurable Φ)
    (ma : Measurable A) (ma' : Measurable A') (eq : Q.map A' = Q.map A)
    (raw : spliceRaw Q Φ ν A A' M c R (2^k * heatMoment ν (129/2))) : spliceSide Q Φ ν A A' (spliceSize M k) c R := by
  obtain ⟨s,b,i,d,j,e⟩ := raw
  obtain ⟨s',eqs⟩ := replica (f := fun ξ => Φ ξ ^ 2) (mΦ.pow_const _) ma ma' eq s
  obtain ⟨i',eqi⟩ := replica (heatMomentMeas (by norm_num : (0:ℝ)<128)) ma ma' eq i
  have pk : 0 < (2:ℝ)^k := by positivity
  have n : 0 ≤ strongWeight ν := by
    have := heatMomentNonneg ν 1
    have := heatMomentNonneg ν 256
    unfold strongWeight; positivity
  have a : (∫ w, Φ (A w)^2 ∂Q) ≤ spliceSize M k * strongWeight ν :=
    b.trans ((mul_le_mul_of_nonneg_left (spectralSquareStrong ν) hm).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold spliceSize; linarith) n))
  have t := heatMomentNonneg ν 256
  refine ⟨(memLp_two_iff_integrable_sq (mΦ.comp ma).aestronglyMeasurable).mpr s,
    (memLp_two_iff_integrable_sq (mΦ.comp ma').aestronglyMeasurable).mpr s',a,eqs.trans_le a,
    ((integrable_const _).add i).add i',?_,j,e.trans ?_⟩
  · rw [integral_add (f := fun w => 1+heatMoment (A w) 128) ((integrable_const (1:ℝ)).add i) i',integral_add (integrable_const (1:ℝ)) i,
      integral_const,probReal_univ,one_smul,eqi,d]
    unfold spliceSize
    nlinarith [mul_le_mul_of_nonneg_left (scaleWide ν (by norm_num : (129/2:ℝ) ∈ Icc (64:ℝ) 256)) pk.le,
      mul_nonneg hm t]
  gcongr
  unfold spliceSize
  linarith


noncomputable def wideTest (ν : FiniteMeasure ℝ) := heatMoment ν 128

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {T : ℝ}

omit m in
theorem rawZoomMean (ν : FiniteMeasure ℝ) (k x : ℝ) (hh : 0 < h) {D : ℝ} (hd : 0 < D) :
    heatMoment (zoomState ν h k x) D = h^(-k)*HeatStart.evolve ν (h*D) x := by
  have eq := heatZoom ν hh hd k x 0
  simp only [zero_sub,heatKernel_neg,mul_zero,add_zero] at eq
  exact eq

theorem halfHeatMean (mean : backwardHeat P F X) (hh : 0 < h) (hT : h ≤ T) (x k : ℝ) :
    P[atZoom wideTest X k (h/2) T x | F (T-h).toNNReal] =ᵐ[P]
      fun w => 2^k * heatMoment (initialZoom X k T h x w) (129/2) := by
  obtain ⟨i,e⟩ := mean (T-h) (h/2) (h/2*128) x (sub_nonneg.mpr hT)
    (by positivity) (by positivity)
  rw [show T-h+h/2 = T-h/2 by ring] at i e
  unfold atZoom wideTest
  simp_rw [rawZoomMean _ k x (by positivity : 0 < h/2) (by norm_num : (0:ℝ)<128)]
  refine (condExp_smul ((h/2)^(-k))
    (fun w => HeatStart.evolve (X (T-h/2).toNNReal w) (h/2*128) x) (F (T-h).toNNReal)).trans ?_
  filter_upwards [e] with w hw
  simp only [Pi.smul_apply,smul_eq_mul,hw,initialZoom]
  rw [rawZoomMean _ k x hh (by norm_num : (0:ℝ)<129/2),
    show h/2+h/2*128 = h*(129/2) by ring,Real.div_rpow hh.le (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  ring

/-- A law for the original two outputs and two independent replicas.
Equality of the original product integral is only an identification of
the conditional law. No estimate of it is imposed. -/
noncomputable def spliceInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω) (k T : ℝ) : Prop :=
  ∃ M c : ℝ, 0 ≤ M ∧ 0 < c ∧ ∀ h x y : ℝ, 0 < h → h ≤ T/2 → x ≠ y →
    let t := (T-h).toNNReal
    let f := atZoom Φ X k (h/2) T x
    let g := atZoom Φ X k (h/2) T y
    let u := atZoom wideTest X k (h/2) T x
    let v := atZoom wideTest X k (h/2) T y
    ∀ᵐ w ∂P, ∃ Q : Measure ((FiniteMeasure ℝ × FiniteMeasure ℝ) ×
        (FiniteMeasure ℝ × FiniteMeasure ℝ)),
      IsProbabilityMeasure Q ∧
      Q.map Prod.snd = (Q.map (fun z => z.1.1)).prod (Q.map (fun z => z.1.2)) ∧
      P[f | F t] w = (∫ z, Φ z.1.1 ∂Q) ∧
      P[g | F t] w = (∫ z, Φ z.1.2 ∂Q) ∧
      P[f*g | F t] w = (∫ z, Φ z.1.1 * Φ z.1.2 ∂Q) ∧
      spliceRaw Q Φ (initialZoom X k T h x w) (fun z => z.1.1) (fun z => z.2.1)
        M c (|x-y|^2/h) (P[u | F t] w) ∧
      spliceRaw Q Φ (initialZoom X k T h y w) (fun z => z.1.2) (fun z => z.2.2)
        M c (|x-y|^2/h) (P[v | F t] w)

theorem productSplice [IsProbabilityMeasure Q] (hm : 0 ≤ M) (hc : 0 < c) (ht : 0 < θ) (hr : 0 ≤ R)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (reg : spectralHolder Φ C θ)
    (ma : Measurable A) (mb : Measurable B) (ma' : Measurable A') (mb' : Measurable B')
    (prod : Q.map (fun w => (A' w,B' w)) = (Q.map A).prod (Q.map B))
    (left : spliceRaw Q Φ ν A A' M c R (2^k * heatMoment ν (129/2)))
    (right : spliceRaw Q Φ ξ B B' M c R (2^k * heatMoment ξ (129/2))) :
    (∫ w, Φ (A w) * Φ (B w) ∂Q) - (∫ w, Φ (A w) ∂Q) * (∫ w, Φ (B w) ∂Q) ≤
      3*spliceC C (spliceSize M k) * Real.exp (-(spliceRate c θ*R)) * (decorWeight ν+decorWeight ξ) := by
  have : IsProbabilityMeasure (Q.map A) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map B) := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr inferInstance
  have ea : Q.map A' = Q.map A := by rw [← Measure.fst_map_prodMk ma' mb',prod,Measure.fst_prod]
  have eb : Q.map B' = Q.map B := by rw [← Measure.snd_map_prodMk ma' mb',prod,Measure.snd_prod]
  rw [← independentProduct mΦ ma mb ma' mb' prod]
  exact spliceCovariance (by unfold spliceSize; positivity) hc ht hr dom reg
    (spliceSideOfRaw hm mΦ ma ma' ea left) (spliceSideOfRaw hm mΦ mb mb' eb right)


theorem covarianceFromSplice (mean : backwardHeat P F X)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < θ)
    (reg : spectralHolder Φ C θ) (joint : spliceInput P F Φ X k T) :
    covarianceInput P F Φ X k T := by
  obtain ⟨L,c,hl,hc,g⟩ := joint
  have hp : 0 < spliceRate c θ := by unfold spliceRate; positivity
  refine ⟨3*spliceC C (spliceSize L k),spliceRate c θ,by unfold spliceC spliceSize; positivity,hp,?_⟩
  intro h x y hh st xy
  have hT : h ≤ T := by linarith
  dsimp only
  filter_upwards [g h x y hh st xy,halfHeatMean mean hh hT x k,
    halfHeatMean mean hh hT y k] with w hw ex ey
  obtain ⟨Q,ip,prod,fx,fy,fxy,l,r⟩ := hw
  rw [ex] at l
  rw [ey] at r
  rw [fx,fy,fxy,mul_div_assoc]
  exact productSplice hl hc ht (by positivity : 0 ≤ |x-y|^2/h) mΦ dom reg
    measurable_fst.fst measurable_fst.snd measurable_snd.fst measurable_snd.snd prod l r

variable [IsProbabilityMeasure P] {α γ ρ β D : ℝ} {μ : FiniteMeasure ℝ} {u : Paths.Field Ω}
  {H : FiniteMeasure ℝ → ℝ} {q : ℝ}

/-- Replace the covariance input on physical scales by one-step
couplings of the conditional outputs, their weighted mean replacement
cost, the original spectral square estimate and the Hölder modulus. -/
theorem fixedFromSplice {A B : ℝ} (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (he : hitEstimates H C) (hb : 0 < β) (hb' : β < 1)
    (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d) (low : positiveBoxes Φ)
    (step : powerSteps P F X (SHEClosed.Joint.scaling α γ) ρ T A)
    (half : halfInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (htheta : 0 < θ) (reg : spectralHolder Φ D θ)
    (joint : spliceInput P F Φ X (SHEClosed.Joint.scaling α γ) T)
    (drift : driftInput P F X (SHEClosed.Joint.scaling α γ) T β M)
    (hm : 0 < M) (hB : 0 ≤ B) (hq : 1 < q)
    (mass : massInput P μ X) (v : variationInput P μ X)
    (first : firstMomentInput P F X u)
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
  have mean := meanOfFirst path mass first v
  exact fixedFromHeat (γ := γ) path mΦ dom ht hr hr' he hb hb' ratio low step half
    (covarianceFromSplice mean mΦ dom htheta reg joint) drift hm hB hq mean power geometry

end CriticalGeometry
