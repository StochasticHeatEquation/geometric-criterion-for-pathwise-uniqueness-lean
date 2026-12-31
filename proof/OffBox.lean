import SectionComparison

/- Exploratory estimates for the unreviewed off-box lemma. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

noncomputable def heatMoment (ν : FiniteMeasure ℝ) (t : ℝ) :=
  ∫ z, heatKernel t z ∂(ν : Measure ℝ)

theorem heatMomentNonneg (ν : FiniteMeasure ℝ) (t : ℝ) : 0 ≤ heatMoment ν t :=
  integral_nonneg fun _ => heatKernel_nonneg _ _

noncomputable def mixedMoment (ν : FiniteMeasure ℝ) :=
  heatMoment ν 1 ^ (1/2048:ℝ) * heatMoment ν (256*402) ^ (2047/2048:ℝ)

noncomputable def peak (t : ℝ) := (Real.sqrt (2*Real.pi*t))⁻¹

noncomputable def mixedFactor :=
  peak 400 * Real.exp 1 / (peak 1 ^ (1/2048:ℝ) * peak (256*402) ^ (2047/2048:ℝ))

theorem mixedFactorPos : 0 < mixedFactor := by unfold mixedFactor peak; positivity

theorem kernelMixed {r y : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hy : |y| ≤ 1/2) (z : ℝ) :
    heatKernel (400+r) (y-z) ≤ mixedFactor *
      (heatKernel 1 z ^ (1/2048:ℝ) * heatKernel (256*402) z ^ (2047/2048:ℝ)) := by
  have time : 0 < 400+r := by linarith [hr.1]
  have up : peak (400+r) ≤ peak 400 := by
    unfold peak
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity)))
  have e : -((y-z)^2)/(2*(400+r)) ≤ 1 +
      (-(z^2)/(2*1)*(1/2048) + -(z^2)/(2*(256*402))*(2047/2048)) := by
    refine le_trans (b := -((y-z)^2)/802) ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg (sq_nonneg (y-z)) (sub_nonneg.mpr hr.2)]
    · obtain ⟨p,q⟩ := abs_le.mp hy
      nlinarith [sq_nonneg (z-2*y),sq_nonneg z]
  have h1 : 0 < peak 1 := by unfold peak; positivity
  have h2 : 0 < peak (256*402) := by unfold peak; positivity
  rw [heatKernel, ite_eq_left time,heatKernel,ite_eq_left zero_lt_one,heatKernel,
    ite_eq_left (show (0:ℝ) < 256*402 by norm_num)]
  refine (mul_le_mul up (Real.exp_le_exp.mpr e) (Real.exp_pos _).le
    (by unfold peak; positivity)).trans_eq ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_mul,Real.exp_mul]
  change _ = mixedFactor * ((peak 1 * _) ^ (1/2048:ℝ) * (peak (256*402) * _) ^ (2047/2048:ℝ))
  rw [Real.mul_rpow h1.le (Real.exp_pos _).le,Real.mul_rpow h2.le (Real.exp_pos _).le]
  unfold mixedFactor
  field_simp

theorem powerMemLp (ν : FiniteMeasure ℝ) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) (q : ℝ) :
    MemLp (fun z => heatKernel t z ^ p) (ENNReal.ofReal q) (ν : Measure ℝ) := by
  refine MemLp.of_bound ((continuous_heatKernel ht).measurable.pow_const p).aestronglyMeasurable
    (heatKernel t 0 ^ p) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (heatKernel_nonneg _ _) _)]
  exact Real.rpow_le_rpow (heatKernel_nonneg _ _) (heatKernel_le_at_zero ht z) hp.le

theorem heatMixed (ν : FiniteMeasure ℝ) {r y : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hy : |y| ≤ 1/2) :
    (∫ z, heatKernel (400+r) (y-z) ∂(ν : Measure ℝ)) ≤ mixedFactor * mixedMoment ν := by
  let f := fun z : ℝ => heatKernel 1 z ^ (1/2048:ℝ)
  let g := fun z : ℝ => heatKernel (256*402) z ^ (2047/2048:ℝ)
  let m := (ν : Measure ℝ)
  have pos (x : ℝ) : 0 ≤ f x := Real.rpow_nonneg (heatKernel_nonneg _ _) _
  have pos' (x : ℝ) : 0 ≤ g x := Real.rpow_nonneg (heatKernel_nonneg _ _) _
  have p : Real.HolderConjugate 2048 (2048/2047) := Real.holderConjugate_iff.mpr (by norm_num)
  have i : MemLp f (ENNReal.ofReal 2048) m := powerMemLp ν zero_lt_one (by norm_num) _
  have j : MemLp g (ENNReal.ofReal (2048/2047)) m := powerMemLp ν (by norm_num) (by norm_num) _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg p (ae_of_all m pos) (ae_of_all m pos') i j
  have e (x) : (f x)^((2048:ℝ)) = heatKernel 1 x := by
    unfold f
    rw [← Real.rpow_mul (heatKernel_nonneg _ _)]
    norm_num
  have d (x) : (g x)^((2048/2047:ℝ)) = heatKernel (256*402) x := by
    unfold g
    rw [← Real.rpow_mul (heatKernel_nonneg _ _)]
    norm_num
  simp_rw [e,d,show 1/(2048/2047:ℝ) = 2047/2048 by norm_num] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h mixedFactorPos.le)
  rw [← integral_const_mul]
  have fg : Integrable (fun x => f x * g x) m := by
    have : MemLp (fun x => f x * g x) 1 m := by
      apply MemLp.of_bound (i.aestronglyMeasurable.mul j.aestronglyMeasurable)
        (heatKernel 1 0 ^ (1/2048:ℝ) * heatKernel (256*402) 0 ^ (2047/2048:ℝ))
      refine ae_of_all _ fun x => ?_
      rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (pos x) (pos' x))]
      exact mul_le_mul (Real.rpow_le_rpow (heatKernel_nonneg _ _)
        (heatKernel_le_at_zero zero_lt_one x) (by norm_num))
        (Real.rpow_le_rpow (heatKernel_nonneg _ _)
          (heatKernel_le_at_zero (by norm_num) x) (by norm_num)) (pos' x) (pos 0)
    exact this.integrable le_rfl
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (fg.const_mul _) (ae_of_all _ fun z => kernelMixed hr hy z)

theorem mixedTail {A B ε : ℝ} (pA : 0 < A) (pB : 0 < B) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ Z Y E : ℝ, 0 ≤ Z → 0 ≤ Y →
      E ≤ A * (Z^(1/2048:ℝ) * Y^(2047/2048:ℝ)) →
      E ≤ B * (1+Z)^(-10:ℝ) → ¬ (1/L ≤ Z ∧ Y ≤ L) →
      E ≤ ε * (Y^(1/4:ℝ) * (1+Z)^(-8:ℝ)) := by
  let M := (B/ε) ^ (4:ℝ)
  have mp : 0 < M := by unfold M; positivity
  let C := A * M ^ (1535/2048:ℝ)
  have cp : 0 < C := by unfold C; positivity
  let d := ε * (2:ℝ)^(-8:ℝ) / C
  have dp : 0 < d := by unfold d; positivity
  let L := max 1 (max M (1 / d^(2048:ℝ)))
  have lp : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L,lp,?_⟩
  intro Z Y E z y small large off
  by_cases h : M ≤ Y
  · have a : B/ε ≤ Y^(1/4:ℝ) := by
      have r := Real.rpow_le_rpow mp.le h (by norm_num : (0:ℝ) ≤ 1/4)
      unfold M at r
      rw [← Real.rpow_mul (by positivity : 0 ≤ B/ε),show (4:ℝ)*(1/4)=1 by norm_num,
        Real.rpow_one] at r
      exact r
    rw [← mul_assoc]
    exact large.trans (mul_le_mul ((div_le_iff₀' he).mp a)
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+Z) (by norm_num))
      (by positivity) (by positivity))
  have my := le_of_not_ge h
  have mz : Z ≤ 1/L := le_of_not_ge fun e => off
    ⟨e,my.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have z1 : Z ≤ 1 := mz.trans (one_div_le_one_div_of_le zero_lt_one
    (show 1 ≤ L from le_max_left _ _) |>.trans (by norm_num))
  have zd : Z ≤ d^(2048:ℝ) := by
    have w : 1 / d^(2048:ℝ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    exact mz.trans ((div_le_iff₀ lp).mpr ((div_le_iff₀' (by positivity)).mp w))
  have q := Real.rpow_le_rpow z zd (by norm_num : (0:ℝ) ≤ 1/2048)
  rw [← Real.rpow_mul dp.le,show (2048:ℝ)*(1/2048)=1 by norm_num,Real.rpow_one] at q
  have y0 := Real.rpow_le_rpow y my (by norm_num : (0:ℝ) ≤ 1535/2048)
  have le : A * (Z^(1/2048:ℝ) * Y^(1535/2048:ℝ)) ≤ ε * (1+Z)^(-8:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul q y0 (by positivity) dp.le) pA.le).trans ?_
    have g : C * d = ε * (2:ℝ)^(-8:ℝ) := mul_div_cancel₀ _ cp.ne'
    calc
      _ = C * d := by unfold C; ring
      _ = _ := g
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+Z) (by linarith) (by norm_num)) he.le
  refine small.trans ?_
  rw [show (2047/2048:ℝ) = 1535/2048 + 1/4 by norm_num,
    Real.rpow_add_of_nonneg y (by norm_num) (by norm_num)]
  exact (show A * (Z^(1/2048:ℝ) * (Y^(1535/2048:ℝ) * Y^(1/4:ℝ))) =
    A * (Z^(1/2048:ℝ) * Y^(1535/2048:ℝ)) * Y^(1/4:ℝ) by ring).trans_le
    ((mul_le_mul_of_nonneg_right le (by positivity)).trans_eq (by ring))

theorem heatMomentMeas {t : ℝ} (ht : 0 < t) :
    Measurable (fun ν : FiniteMeasure ℝ => heatMoment ν t) := by
  let g := BoundedContinuousFunction.mkOfBound
    (⟨heatKernel t,continuous_heatKernel ht⟩ : C(ℝ,ℝ)) (heatKernel t 0) (by
      intro x y
      rw [Real.dist_eq,abs_le]
      change -_ ≤ heatKernel t x - heatKernel t y ∧ heatKernel t x - heatKernel t y ≤ _
      constructor <;> linarith [heatKernel_nonneg t x, heatKernel_nonneg t y,
        heatKernel_le_at_zero ht x, heatKernel_le_at_zero ht y])
  exact SHEClosed.Conditional.pairing_measurable g

theorem mixedMeas : Measurable mixedMoment :=
  ((heatMomentMeas zero_lt_one).pow_const _).mul
    ((heatMomentMeas (show (0:ℝ) < 256*402 by norm_num)).pow_const _)

theorem mixedNonneg (ν : FiniteMeasure ℝ) : 0 ≤ mixedMoment ν :=
  mul_nonneg (Real.rpow_nonneg (heatMomentNonneg _ _) _) (Real.rpow_nonneg (heatMomentNonneg _ _) _)

attribute [local instance] rectangleProb
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {h k l x α γ b ρ : ℝ}
    {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {U H I : Ω → ℝ × ℝ → ℝ}

/-- The event where a nonnegative predictable bound is violated automatically
localizes the bound. No moment assumption on the bound is needed. -/
theorem rectangleMajorant {B : Ω → ℝ × ℝ → ℝ} {K : Ω → ℝ}
    (ib : Integrable (Function.uncurry B) (P.prod rectangle))
    (mk : Measurable[F s] K) (pk : ∀ w, 0 ≤ K w)
    (test : ∀ᵐ z ∂rectangle, ∀ A, MeasurableSet[F s] A → IntegrableOn K A P →
      (∫ w in A, B w z ∂P) ≤ ∫ w in A, K w ∂P) :
    ∀ᵐ w ∂P, P[fun a => ∫ z, B a z ∂rectangle | F s] w ≤ K w := by
  let Y := P[fun a => ∫ z, B a z ∂rectangle | F s]
  let A := {w | K w < Y w}
  have ma : MeasurableSet[F s] A := measurableSet_lt mk stronglyMeasurable_condExp.measurable
  have am := F.le s _ ma
  have inA : ∀ᵐ w ∂P.restrict A, K w < Y w := ae_restrict_mem am
  have iy : IntegrableOn Y A P := integrable_condExp.integrableOn
  have ik : IntegrableOn K A P := iy.mono'
    ((mk.mono (F.le s) le_rfl).aestronglyMeasurable.restrict) (inA.mono fun w e =>
      (Real.norm_of_nonneg (pk w)).trans_le e.le)
  have cmp : (∫ w in A, Y w ∂P) ≤ ∫ w in A, K w ∂P := by
    unfold Y
    erw [setIntegral_condExp (F.le s) ib.integral_prod_left ma]
    have ia := ib.mono_measure (Measure.prod_mono
      (show P.restrict A ≤ P from Measure.restrict_le_self) le_rfl)
    erw [integral_integral_swap ia]
    have z := integral_mono_ae ia.integral_prod_right (integrable_const (∫ w in A, K w ∂P))
      (test.mono fun _ e => e A ma ik)
    simp only [integral_const,probReal_univ,one_smul] at z
    exact z
  have zero := (integral_eq_zero_iff_of_nonneg_ae
    (inA.mono fun w hw => sub_nonneg.mpr hw.le) (iy.sub ik)).mp (by
      refine le_antisymm ?_ (integral_nonneg_of_ae (inA.mono fun w hw => sub_nonneg.mpr hw.le))
      rw [integral_sub iy ik]
      exact sub_nonpos.mpr cmp)
  filter_upwards [(ae_restrict_iff' am).mp zero] with w hw
  exact le_of_not_gt fun e => (sub_pos.mpr e).ne' (hw e)

noncomputable def heatControl := 2 * Real.exp (1/2) * mixedFactor

theorem heatControlPos : 0 < heatControl :=
  mul_pos (by positivity) mixedFactorPos

set_option maxHeartbeats 550000 in
theorem individualRectangle {σ : ℝ} (sig : |σ| ≤ 1) (st : s ≤ t)
    (hh : 0 < h) (hu : h ≤ 1) (x : ℝ) {N : Ω → FiniteMeasure ℝ}
    (mN : Measurable[F s] N)
    (iu : Integrable (Function.uncurry U) (P.prod rectangle))
    (iH : Integrable (Function.uncurry H) (P.prod rectangle))
    (side : ∀ w z, |U w z| ≤ 2 * I w z + σ * U w z)
    (signed : ∀ᵐ z ∂rectangle, ∀ᵐ w ∂P, |P[fun a => U a z | F t] w| ≤ H w z)
    (mean : ∀ᵐ z ∂rectangle, Integrable (fun a => I a z) P ∧
      ∀ᵐ w ∂P, P[fun a => I a z | F s] w ≤
        ∫ y, heatKernel (400+z.1) (z.2-y) ∂(N w : Measure ℝ)) :
    ∀ᵐ w ∂P, P[fun a => ∫ z, boxError h x U H a z ∂rectangle | F s] w ≤
      heatControl * mixedMoment (N w) := by
  apply rectangleMajorant (K := fun w => heatControl * mixedMoment (N w)) (boxErrorIntegrable hh hu x iu iH)
    (measurable_const.mul (mixedMeas.comp mN)) (fun _ => mul_nonneg heatControlPos.le (mixedNonneg _))
  filter_upwards [iu.prod_left_ae,iH.prod_left_ae,signed,mean,ratioBound hh hu x,rectangleAE]
    with z i j sign em r zr
  intro A ma ia
  have mt := F.mono st _ ma
  have ui : Integrable (fun w => U w z) P := i
  have hi : Integrable (fun w => H w z) P := j
  have su : σ * (∫ w in A, U w z ∂P) ≤ (∫ w in A, H w z ∂P) := by
    rw [← setIntegral_condExp (F.le t) ui mt,← integral_const_mul]
    refine integral_mono_ae ((integrable_condExp.const_mul _).integrableOn) hi.integrableOn ?_
    filter_upwards [ae_restrict_of_ae sign] with w e
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) sig).trans e))
  have absb : (∫ w in A, |U w z| ∂P) ≤
      2 * (∫ w in A, I w z ∂P) + σ * (∫ w in A, U w z ∂P) := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((em.1.const_mul _).integrableOn) ((ui.const_mul _).integrableOn)]
    exact integral_mono ui.abs.integrableOn
      (((em.1.const_mul _).integrableOn).add ((ui.const_mul _).integrableOn)) fun w => side w z
  unfold boxError
  rw [integral_const_mul,integral_sub ui.abs.integrableOn hi.integrableOn]
  refine le_trans (mul_le_mul_of_nonneg_left (show
    (∫ w in A, |U w z| ∂P) - (∫ w in A, H w z ∂P) ≤
    2 * (∫ w in A, I w z ∂P) by linarith) r.1) ?_
  rw [← setIntegral_condExp (F.le s) em.1 ma,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae ((integrable_condExp.const_mul _).const_mul _).integrableOn ia ?_
  filter_upwards [ae_restrict_of_ae em.2] with w e
  have z0 := e.trans (heatMixed _ zr.1 zr.2)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z0
    (by norm_num : (0:ℝ) ≤ 2)) r.1).trans ?_
  refine (mul_le_mul_of_nonneg_right r.2.1
    (mul_nonneg (by norm_num) (mul_nonneg mixedFactorPos.le (mixedNonneg _)))).trans_eq ?_
  unfold heatControl
  ring

theorem absoluteHeatDifference {ν ξ : FiniteMeasure ℝ} {f g : ℝ → ℝ≥0}
    (mf : Measurable f) (mg : Measurable g) (d : (ν : Measure ℝ) = Paths.densityMeasure f)
    (e : (ξ : Measure ℝ) = Paths.densityMeasure g) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |HeatStart.evolve ν r x - HeatStart.evolve ξ r x| ≤ HeatStart.evolve (variationState ν ξ) r x := by
  let φ (y : ℝ) := heatKernel r (x-y)
  have c : Continuous φ := (continuous_heatKernel hr).comp (continuous_const.sub continuous_id)
  have b : ∀ᵐ y, ‖φ y‖ ≤ heatKernel r 0 := ae_of_all _ fun y =>
    (Real.norm_of_nonneg (heatKernel_nonneg _ _)).trans_le (heatKernel_le_at_zero hr _)
  have i := (densitySigned mf d).1.mul_bdd c.aestronglyMeasurable b
  have j := (densitySigned mg e).1.mul_bdd c.aestronglyMeasurable b
  unfold HeatStart.evolve
  rw [variationDensity mf mg d e,d,e,Paths.densityMeasure,Paths.densityMeasure,
    integral_withDensity_eq_integral_smul mf,integral_withDensity_eq_integral_smul mg]
  change |(∫ y, (f y : ℝ)*φ y) - (∫ y, (g y : ℝ)*φ y)| ≤ _
  rw [← integral_sub i j]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ φ y from heatKernel_nonneg _ _)]

/-- A one-solution physical-unit heat first moment. Only a.e. future
space-time output is requested for each fixed deterministic restart. -/
noncomputable def firstMomentInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure ℝ), a < p.1 →
    Integrable (fun w => (u p.1.toNNReal w p.2 : ℝ)) P ∧
      P[fun w => (u p.1.toNNReal w p.2 : ℝ) | F a.toNNReal] =ᵐ[P]
        fun w => HeatStart.evolve (X a.toNNReal w) (p.1-a) p.2

omit [IsProbabilityMeasure P] in
theorem heightMean (m1 : firstMomentInput P F X u) (hh : 0 < h) {a : ℝ}
    (ha : 0 < a) (al : a ≤ l) (k x : ℝ) :
    ∀ᵐ z ∂rectangle, Integrable (fun w => zoomHeight u h k l x w z) P ∧
      P[fun w => zoomHeight u h k l x w z | F a.toNNReal] =ᵐ[P]
        fun w => h^(-k) * HeatStart.evolve (X a.toNNReal w)
          (l+h*z.1-a) (x+Real.sqrt h*z.2) := by
  have q (c : ℝ) {b : ℝ} (pb : 0 < b) :
      QuasiMeasurePreserving (fun r : ℝ => c+b*r) volume volume :=
    (measurePreserving_add_left volume c).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume pb.ne')
  have e := (q l hh).prodMap (q x (Real.sqrt_pos.mpr hh))
  have qr := e.mono_left (Measure.absolutelyContinuous_of_le
    (show rectangle ≤ (volume : Measure ℝ).prod (volume : Measure ℝ) from
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))
  filter_upwards [qr.ae (m1 a ha), (Measure.quasiMeasurePreserving_fst (ν := slabSpace)).ae slabPositive] with z b p
  obtain ⟨i,j⟩ := b (show a < l+h*z.1 from al.trans_lt (lt_add_of_pos_right _ (mul_pos hh p)))
  refine ⟨i.const_mul _,?_⟩
  let f (w : Ω) := (u (l+h*z.1).toNNReal w (x+Real.sqrt h*z.2) : ℝ)
  have c := condExp_smul (μ := P) (h^(-k)) f (F a.toNNReal)
  filter_upwards [j,c] with w e r
  exact r.trans (congrArg (fun b => h^(-k)*b) e)

omit [IsProbabilityMeasure P] in
theorem earlyHeightMean (m1 : firstMomentInput P F X u) (hh : 0 < h) (hl : 400*h < l) (k x : ℝ) :
    ∀ᵐ z ∂rectangle, Integrable (fun w => zoomHeight u h k l x w z) P ∧
      ∀ᵐ w ∂P, P[fun a => zoomHeight u h k l x a z | F (l-400*h).toNNReal] w ≤
        ∫ y, heatKernel (400+z.1) (z.2-y) ∂(startState X k h l x w : Measure ℝ) := by
  filter_upwards [heightMean m1 hh (sub_pos.mpr hl) (by linarith : l-400*h ≤ l) k x,rectangleAE]
    with z e zr
  refine ⟨e.1,?_⟩
  filter_upwards [e.2] with w ew
  rw [ew,show l+h*z.1-(l-400*h) = h*(400+z.1) by ring]
  exact (heatZoom _ hh (by linarith [zr.1.1] : 0 < 400+z.1) k x z.2).symm.le

omit [IsProbabilityMeasure P] in
theorem signedHeightMean (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : firstMomentInput P F X u) (my : firstMomentInput P F Y v)
    (hh : 0 < h) (hl : 0 < l) (k x : ℝ) :
    ∀ᵐ z ∂rectangle, ∀ᵐ w ∂P,
      |P[fun a => differenceField u v k h l x a z | F l.toNNReal] w| ≤ heatField X Y k h l x w z := by
  obtain ⟨a,_,ca,ea⟩ := SHEClosed.Joint.continuous_slice px l hl
  obtain ⟨b,_,cb,eb⟩ := SHEClosed.Joint.continuous_slice py l hl
  filter_upwards [heightMean mx hh hl le_rfl k x,heightMean my hh hl le_rfl k x,
    (Measure.quasiMeasurePreserving_fst (ν := slabSpace)).ae slabPositive] with z i j p
  filter_upwards [ea,eb,i.2,j.2,condExp_sub i.1 j.1 (F l.toNNReal)] with w d e r q sub
  have v : P[fun a => differenceField u v k h l x a z | F l.toNNReal] w =
      P[fun a => zoomHeight u h k l x a z | F l.toNNReal] w -
      P[fun a => zoomHeight v h k l x a z | F l.toNNReal] w := sub
  rw [v,r,q,add_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh _),
    heatField,zoomVariation _ _ hh,heatZoom _ hh p]
  exact mul_le_mul_of_nonneg_left
    (absoluteHeatDifference (ca w).measurable (cb w).measurable d e (mul_pos hh p) _) (by positivity)

end CriticalGeometry
