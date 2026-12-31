import DriftCover

/- Conditional two-centre estimates in physical coordinates. Restrict all
integrals to a past event. No disintegration or restarted driver is assumed. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α γ β k ρ T A c M s x y z v : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {Φ : FiniteMeasure ℝ → ℝ} {E : Set Ω}

noncomputable def boxPoint (x s y : ℝ) := x + Real.sqrt s * y

theorem boxSeparation (hs : 0 < s) (x y z : ℝ) (ne : y ≠ z) :
    boxPoint x s y ≠ boxPoint x s z ∧
    |boxPoint x s y - boxPoint x s z|^2 = s * |y-z|^2 := by
  have ps := Real.sqrt_pos.mpr hs
  unfold boxPoint
  constructor
  · exact fun h => ne (mul_left_cancel₀ ps.ne' (add_left_cancel h))
  · rw [add_sub_add_left_eq_sub,← mul_sub, sq_abs, sq_abs,mul_pow,Real.sq_sqrt hs.le]

noncomputable def unitField (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (k ρ T s x v : ℝ) (w : Ω) (y : ℝ) :=
  v^(-ρ) * atZoom Φ X k (s*v) T (boxPoint x s y) w

noncomputable def unitPair (Q : Measure Ω) (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (k ρ T s x y z v : ℝ) :=
  v^(-ρ) * v^(-ρ) * (∫ w, atZoom Φ X k (s*v) T (boxPoint x s y) w *
    atZoom Φ X k (s*v) T (boxPoint x s z) w ∂Q)

noncomputable def localProfile (P : Measure Ω) (E : Set Ω) (X : Paths.Process Ω)
    (k ρ T s x M : ℝ) : Prop :=
  ∀ y ∈ Icc (-1:ℝ) 1, ∀ v : ℝ, 0 < v → v ≤ 1/4 →
    (∫ w in E, atZoom momentWeight X k (s*v) T (boxPoint x s y) w ∂P) ≤
      M * P.real E * v^ρ

theorem smallScale (hs : 0 < s) (st : s ≤ T) (hv : 0 < v) (le : v ≤ 1/4) :
    0 < s*v ∧ s*v ≤ T/2 ∧ T-s ≤ T-s*v := by
  have i := mul_le_mul_of_nonneg_left le hs.le
  exact ⟨by positivity,by linarith,by linarith⟩

theorem smallIntegrable (pr : profileInput P X k ρ T)
    (hs : 0 < s) (st : s ≤ T) (hv : 0 < v) (le : v ≤ 1/4) (y : ℝ) :
    Integrable (atZoom momentWeight X k (s*v) T y) P := by
  obtain ⟨_,_,i⟩ := pr y y
  have r := smallScale hs st hv le
  exact (i _ r.1 r.2.1 _ ⟨le_rfl,le_rfl⟩).1

theorem unitPairPoint (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (pr : profileInput P X k ρ T) (hs : 0 < s) (st : s ≤ T)
    (p : localProfile P E X k ρ T s x M) (hy : y ∈ Icc (-1:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1)
    (hv : 0 < v) (le : v ≤ 1/4) :
    unitPair (P.restrict E) Φ X k ρ T s x y z v ≤ 2*(M*P.real E)*v^(-ρ) := by
  have i := smallIntegrable pr hs st hv le
  let Y := boxPoint x s y
  let Z := boxPoint x s z
  have j := (productProfile path mΦ dom (i Y) (i Z)).1
  have h (w) : atZoom Φ X k (s*v) T Y w * atZoom Φ X k (s*v) T Z w ≤
      atZoom momentWeight X k (s*v) T Y w + atZoom momentWeight X k (s*v) T Z w := by
    unfold atZoom
    generalize zoomState (X (T-s*v).toNNReal w) (s*v) k Y = a
    generalize zoomState (X (T-s*v).toNNReal w) (s*v) k Z = b
    nlinarith [squareWeightLe dom a,squareWeightLe dom b,sq_nonneg (Φ a - Φ b)]
  have t := integral_mono (μ := P.restrict E) j.integrableOn ((i Y).add (i Z)).integrableOn h
  rw [integral_add' (i Y).integrableOn (i Z).integrableOn] at t
  refine (mul_le_mul_of_nonneg_left (t.trans (add_le_add (p _ hy v hv le) (p _ hz v hv le)))
    (by positivity : 0 ≤ v^(-ρ)*v^(-ρ))).trans_eq ?_
  rw [Real.rpow_neg hv.le]
  have pos := Real.rpow_pos_of_pos hv ρ
  field_simp
  ring

variable [IsProbabilityMeasure P]

theorem restrictedRaw {t : ℝ≥0} {f g a b L R : Ω → ℝ} {q J : ℝ}
    (ms : MeasurableSet[F t] E)
    (fg : Integrable (f*g) P) (ii : Integrable (a*b) P) (iL : Integrable L P) (iR : Integrable R P)
    (left : P[f | F t] =ᵐ[P] fun w => q*a w)
    (right : P[g | F t] =ᵐ[P] fun w => q*b w)
    (cov : ∀ᵐ w ∂P, P[f*g | F t] w - P[f | F t] w * P[g | F t] w ≤ J*(L w + R w)) :
    (∫ w in E, f w*g w ∂P) ≤ q*q*(∫ w in E, a w*b w ∂P) +
      J*((∫ w in E, L w ∂P) + ∫ w in E, R w ∂P) := by
  have h : P[f*g | F t] ≤ᵐ[P] (q*q) • (a*b) + J • (L+R) := by
    filter_upwards [left,right,cov] with w p r d
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    rw [p,r] at d
    linarith
  have e := integral_mono_ae (μ := P.restrict E) integrable_condExp.integrableOn
    ((ii.smul (q*q)).add ((iL.add iR).smul J)).integrableOn (ae_restrict_of_ae h)
  rw [setIntegral_condExp (F.le t) fg ms,integral_add' (ii.smul _).integrableOn
    ((iL.add iR).smul _).integrableOn] at e
  simp only [Pi.smul_apply] at e
  rw [integral_smul,integral_smul,integral_add' iL.integrableOn iR.integrableOn] at e
  exact e

theorem unitPairStep (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (pr : profileInput P X k ρ T) (hs : 0 < s) (st : s ≤ T)
    (ms : MeasurableSet[F (T-s).toNNReal] E)
    (p : localProfile P E X k ρ T s x M) (hy : y ∈ Icc (-1:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1)
    (hv : 0 < v) (le : v ≤ 1/4) (ha : 0 ≤ A) (half : halfInput P F Φ X k ρ T)
    (cov : let t := (T-s*v).toNNReal
           let f := atZoom Φ X k (s*v/2) T (boxPoint x s y)
           let g := atZoom Φ X k (s*v/2) T (boxPoint x s z)
           ∀ᵐ w ∂P, P[f*g | F t] w - P[f | F t] w * P[g | F t] w ≤
             A * Real.exp (-(c*|y-z|^2/v)) *
               (atZoom decorWeight X k (s*v) T (boxPoint x s y) w +
                atZoom decorWeight X k (s*v) T (boxPoint x s z) w)) :
    unitPair (P.restrict E) Φ X k ρ T s x y z (v/2) ≤ unitPair (P.restrict E) Φ X k ρ T s x y z v +
      stepCost A (M*P.real E) ρ * v^(-ρ) * Real.exp (-(c*|y-z|^2/v)) := by
  let J := A * Real.exp (-(c*|y-z|^2/v))
  have j : 0 ≤ J := by unfold J; positivity
  have d := smallScale hs st hv le
  have q := F.mono (Real.toNNReal_mono d.2.2) _ ms
  let Y := boxPoint x s y
  let Z := boxPoint x s z
  have i := smallIntegrable pr hs st hv le
  have i' := smallIntegrable pr hs st (show 0 < v/2 by positivity) (by linarith)
  rw [← mul_div_assoc] at i'
  have a := restrictedRaw (J := J) q
    (productProfile path mΦ dom (i' Y) (i' Z)).1 (productProfile path mΦ dom (i Y) (i Z)).1
    (i Y) (i Z) (half _ Y d.1 d.2.1) (half _ Z d.1 d.2.1) (by
      filter_upwards [cov] with w e
      exact e.trans (mul_le_mul_of_nonneg_left
        (add_le_add (decorWeightLe _) (decorWeightLe _)) j))
  have b := a.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (p _ hy v hv le) (p _ hz v hv le)) j))
  unfold unitPair
  rw [← mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ (v/2)^(-ρ)*(v/2)^(-ρ))).trans_eq ?_
  rw [mul_add,← mul_assoc,mul_mul_mul_comm ((v/2)^(-ρ)) _ _ _,halfNormalize hv]
  unfold J stepCost
  congr 1
  rw [rpowHalf hv,Real.rpow_neg hv.le]
  have pos := Real.rpow_pos_of_pos hv ρ
  field_simp
  ring


omit [IsProbabilityMeasure P] in
theorem unitPairDensity (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (pr : profileInput P X k ρ T) (hs : 0 < s) (st : s ≤ T)
    (hv : 0 < v) (le : v ≤ 1/4) (E : Set Ω) (x y z : ℝ) :
    (∫⁻ w in E, ENNReal.ofReal (unitField Φ X k ρ T s x v w y) *
      ENNReal.ofReal (unitField Φ X k ρ T s x v w z) ∂P) =
      ENNReal.ofReal (unitPair (P.restrict E) Φ X k ρ T s x y z v) := by
  have i := smallIntegrable pr hs st hv le
  have j := (productProfile path mΦ dom (i (boxPoint x s y)) (i (boxPoint x s z))).1
  have b := (j.const_mul (v^(-ρ)*v^(-ρ))).integrableOn (s := E)
  simp only [Pi.mul_apply,IntegrableOn] at b
  unfold unitPair
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal b (ae_of_all _ fun _ =>
    mul_nonneg (by positivity) (mul_nonneg (dom _).1 (dom _).1))]
  refine lintegral_congr fun w => ?_
  have p : 0 ≤ unitField Φ X k ρ T s x v w y := mul_nonneg (by positivity) (dom _).1
  rw [← ENNReal.ofReal_mul p]
  unfold unitField
  rw [mul_mul_mul_comm]

noncomputable def unitTwo (P : Measure Ω) (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (k ρ T M C : ℝ) (F : Filtration ℝ≥0 m) : Prop :=
  ∀ s x : ℝ, 0 < s → s ≤ T → ∀ E, MeasurableSet[F (T-s).toNNReal] E →
    localProfile P E X k ρ T s x M →
    ∀ v : ℝ, 0 < v → v ≤ 1/4 → ∀ y ∈ Icc (-1:ℝ) 1, ∀ z ∈ Icc (-1:ℝ) 1, y ≠ z →
      (∫⁻ w in E, ENNReal.ofReal (unitField Φ X k ρ T s x v w y) *
        ENNReal.ofReal (unitField Φ X k ρ T s x v w z) ∂P) ≤
          ENNReal.ofReal (P.real E * C * (min (max v (|y-z|^2)) 1)^(-ρ))

theorem unitTwoFromCovariance (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hr : 0 < ρ) (hr' : ρ < 1) (pr : profileInput P X k ρ T)
    (half : halfInput P F Φ X k ρ T) (cov : covarianceInput P F Φ X k T)
    (hm : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ unitTwo P Φ X k ρ T M C F := by
  obtain ⟨A,c,ha,hc,cov⟩ := cov
  have b : 0 ≤ stepCost A M ρ := by unfold stepCost; positivity
  refine ⟨pairFactor (2*M) (stepCost A M ρ) c ρ (1/4),
    pairFactorNonneg (by positivity) b hc hr' (by norm_num),
    fun s x hs st E ms p v hv le y hy z hz ne => ?_⟩
  have nz : 0 ≤ M * P.real E := mul_nonneg hm measureReal_nonneg
  have scale : P.real E * pairFactor (2*M) (stepCost A M ρ) c ρ (1/4) =
      pairFactor (2*(M*P.real E)) (stepCost A (M*P.real E) ρ) c ρ (1/4) := by
    unfold pairFactor stepCost stepBudget
    ring
  rw [unitPairDensity path mΦ dom pr hs st hv le,scale]
  refine ENNReal.ofReal_le_ofReal (dyadicPairBound
    (U := unitPair (P.restrict E) Φ X k ρ T s x y z)
    (by positivity) (by unfold stepCost; positivity) hc hr hr' (by norm_num)
    (fun _ => unitPairPoint path mΦ dom pr hs st p hy hz) ?_ hv le)
  intro t pt lt
  have d := smallScale hs st pt lt
  obtain ⟨neq,r⟩ := boxSeparation hs x y z ne
  have e := cov (s*t) _ _ d.1 d.2.1 neq
  have id : c*|boxPoint x s y - boxPoint x s z|^2/(s*t) = c*|y-z|^2/t := by
    rw [r]
    field_simp
  dsimp only at e
  rw [id] at e
  exact unitPairStep path mΦ dom pr hs st ms p hy hz pt lt ha half e

omit [IsProbabilityMeasure P] in
theorem boxCompose {V : Type*} [MeasurableSpace V] {Y : Ω → V} (my : Measurable Y)
    {f : V → ℝ → ℝ} (mf : Measurable (fun p : V × ℝ => f p.1 p.2)) (x s C : ℝ) :
    Measurable fun p : Ω × ℝ => C * f (Y p.1) (boxPoint x s p.2) := by
  have b : Measurable (fun p : V × ℝ => (p.1,boxPoint x s p.2)) := by unfold boxPoint; fun_prop
  exact measurablePairComp my (f := fun a y => f a (boxPoint x s y)) (mf.comp b) C

omit [IsProbabilityMeasure P] in
theorem unitFieldMeas (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (k ρ T s x v : ℝ) :
    Measurable (fun p : Ω × ℝ => unitField Φ X k ρ T s x v p.1 p.2) :=
  boxCompose (Y := X (T-s*v).toNNReal) path.adapted.measurable
    (f := fun ν z => Φ (zoomState ν (s*v) k z)) (mΦ.comp (zoomJoint (s*v) k)) x s _

omit m in
theorem unitFieldNonneg (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hv : 0 < v) (X : Paths.Process Ω) (k ρ T s x : ℝ) (w : Ω) (y : ℝ) :
    0 ≤ unitField Φ X k ρ T s x v w y := mul_nonneg (Real.rpow_nonneg hv.le _) (dom _).1

end CriticalGeometry
