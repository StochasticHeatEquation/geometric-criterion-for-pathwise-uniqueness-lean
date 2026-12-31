import ResidualClock
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

attribute [local instance] slabTimeProb slabSpaceProb

noncomputable def rectangle := slabTime.prod slabSpace

theorem rectangleProb : IsProbabilityMeasure rectangle := by unfold rectangle; infer_instance

attribute [local instance] rectangleProb

theorem rectangleLe : rectangle ≤ slab := Measure.prod_mono le_rfl Measure.restrict_le_self

theorem rectangleAE : ∀ᵐ z ∂rectangle, z.1 ∈ Icc (0:ℝ) 1 ∧ |z.2| ≤ 1/2 := by
  have a : ∀ᵐ r ∂slabTime, r ∈ Icc 0 1 := ae_restrict_mem measurableSet_Icc
  have b : ∀ᵐ y ∂slabSpace, |y| ≤ 1/2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  exact ((Measure.quasiMeasurePreserving_fst (ν := slabSpace)).ae a).and
    ((Measure.quasiMeasurePreserving_snd (μ := slabTime)).ae b)

noncomputable def ratio (h x : ℝ) (p : ℝ × ℝ) :=
  weight (x+Real.sqrt h*p.2) / weight x

noncomputable def heatWeight (p : ℝ × ℝ) := heatKernel (4-2*p.1) p.2

noncomputable def boxFactor := Real.exp (1/2) * 2 / heatKernel 2 1

theorem boxFactorPos : 0 < boxFactor := by
  unfold boxFactor
  have := heatKernel_pos (by norm_num : (0:ℝ) < 2) 1
  positivity

theorem ratioBound {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (x : ℝ) :
    ∀ᵐ p ∂rectangle, 0 ≤ ratio h x p ∧ ratio h x p ≤ Real.exp (1/2) ∧
      ratio h x p ≤ boxFactor * heatWeight p := by
  filter_upwards [rectangleAE] with p hp
  obtain ⟨r,y⟩ := hp
  have w : 0 < weight x := Real.exp_pos _
  have d : ratio h x p ≤ Real.exp (1/2) := by
    rw [ratio,div_le_iff₀ w,mul_comm (Real.exp _) (weight x)]
    apply (weightTangent x _).trans
    apply mul_le_mul_of_nonneg_left _ w.le
    apply Real.exp_le_exp.mpr
    rw [add_sub_cancel_left]
    have hx : |-x / Real.sqrt (1+x^2)| ≤ 1 := by
      rw [abs_div,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _),
        div_le_iff₀ (by positivity),one_mul]
      exact Real.abs_le_sqrt (by linarith)
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have h' := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_one] at h'
    exact (mul_le_of_le_one_left (by positivity) hx).trans
      ((mul_le_of_le_one_left (abs_nonneg _) h').trans y)
  have ht : 2 ≤ 4-2*p.1 := by linarith [r.2]
  have ht' : 4-2*p.1 ≤ 4 := by linarith [r.1]
  have q : heatKernel 2 1 ≤ heatKernel 2 p.2 := by
    simp only [heatKernel,ite_eq_left (show (0:ℝ)<2 by norm_num)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have sq : p.2^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg p.2) (show |p.2| ≤ 1 by linarith) 2
    linarith
  have k : heatKernel 2 1 ≤ 2 * heatWeight p := by
    refine (q.trans (kernelCompare (by norm_num) ht p.2)).trans
      (mul_le_mul_of_nonneg_right ?_ (heatKernel_nonneg _ _))
    rw [div_le_iff₀ (by positivity)]
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact ⟨by positivity,by linarith⟩
  refine ⟨div_nonneg (Real.exp_pos _).le w.le,d,d.trans ?_⟩
  rw [boxFactor,div_mul_eq_mul_div,le_div_iff₀ (heatKernel_pos (by norm_num) _),mul_assoc]
  exact mul_le_mul_of_nonneg_left k (Real.exp_pos _).le

theorem boxCauchy {g : ℝ × ℝ → ℝ} (mg : Measurable g)
    (ig : Integrable (fun z => (g z)^2) slab) :
    Integrable g rectangle ∧ (∫ z, g z ∂rectangle) ≤ Real.sqrt (∫ z, (g z)^2 ∂slab) := by
  have i := ig.mono_measure rectangleLe
  have j : Integrable g rectangle := by
    refine ((integrable_const (1:ℝ)).add i).mono' mg.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply,Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (g z - 1),sq_nonneg (g z + 1)]
  let t := ∫ z, g z ∂rectangle
  have v : 0 ≤ ∫ z, (g z ^ 2 - (2*t)*g z) + t^2 ∂rectangle := by
    apply integral_nonneg
    intro z
    change 0 ≤ g z ^ 2 - (2*t)*g z + t^2
    nlinarith [sq_nonneg (g z-t)]
  erw [integral_add (i.sub (j.const_mul (2*t))) (integrable_const (t^2)),
    integral_sub' i (j.const_mul (2*t)),integral_const_mul,integral_const] at v
  simp only [probReal_univ,one_smul] at v
  refine ⟨j,Real.le_sqrt_of_sq_le (le_trans ?_ (integral_mono_measure rectangleLe
    (ae_of_all _ fun z => sq_nonneg (g z)) ig))⟩
  change t^2 ≤ _
  change 0 ≤ (∫ z, g z^2 ∂rectangle) - 2*t*t + t^2 at v
  linarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0}

theorem conditionalSign {B : Ω → ℝ} (ib : Integrable B P)
    (test : ∀ A, MeasurableSet[F t] A → (∫ w in A, B w ∂P) ≤ 0) :
    ∀ᵐ w ∂P, P[B | F t] w ≤ 0 := by
  let A := {w | 0 < P[B | F t] w}
  have ma : MeasurableSet[F t] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have h : (∫ w in A, P[B | F t] w ∂P) ≤ 0 := by
    rw [setIntegral_condExp (F.le t) ib ma]
    exact test A ma
  have q : 0 ≤ᵐ[P.restrict A] P[B | F t] :=
    (ae_restrict_mem (F.le t _ ma)).mono fun _ h => le_of_lt h
  have z := (integral_eq_zero_iff_of_nonneg_ae q integrable_condExp.integrableOn).mp
    (h.antisymm (integral_nonneg_of_ae q))
  filter_upwards [(ae_restrict_iff' (F.le t _ ma)).mp z] with w hw
  exact le_of_not_gt (fun h => h.ne' (hw h))

theorem rectangleSign {B : Ω → ℝ × ℝ → ℝ} (st : s ≤ t)
    (ib : Integrable (Function.uncurry B) (P.prod rectangle))
    (test : ∀ᵐ z ∂rectangle, ∀ A, MeasurableSet[F t] A → (∫ w in A, B w z ∂P) ≤ 0) :
    ∀ᵐ w ∂P, P[fun w => ∫ z, B w z ∂rectangle | F s] w ≤ 0 := by
  apply conditionalSign ib.integral_prod_left
  intro A ma
  have restr := ib.mono_measure (Measure.prod_mono
    (show P.restrict A ≤ P from Measure.restrict_le_self) le_rfl)
  erw [integral_integral_swap restr]
  exact integral_nonpos_of_ae (test.mono fun z hz => hz A (F.mono st _ ma))

omit [IsProbabilityMeasure P] in
theorem conditionalRoot {R : Ω → ℝ} (ir : Integrable R P) (pr : ∀ w, 0 ≤ R w)
    {α : ℝ} (ha : 1 < α) :
    ∀ᵐ w ∂P, P[fun w => R w ^ (1/α) | F s] w ≤ P[R | F s] w ^ (1/α) := by
  let f (w) := R w ^ (1/α)
  have e : (fun w => ‖f w‖^α) = R := by
    funext w
    unfold f
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (pr w) _),one_div,
      Real.rpow_inv_rpow (pr w) (by linarith)]
  have i : Integrable (fun w => ‖f w‖^α) P := e.symm ▸ ir
  have q := Integrable.norm_condExp_rpow_le (m := F s) ha.le i
  rw [e] at q
  filter_upwards [q] with w hw
  have hp : 0 < α := by linarith
  change ‖P[f | F s] w‖^α ≤ _ at hw
  have le := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hw (inv_nonneg.mpr hp.le)
  rw [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] at le
  rw [← one_div] at le
  exact (le_abs_self (P[f | F s] w)).trans le


noncomputable def boxError (h x : ℝ) (U H : Ω → ℝ × ℝ → ℝ) (w : Ω) (z : ℝ × ℝ) :=
  ratio h x z * (|U w z|-H w z)

noncomputable def weightedDiff (U V : Ω → ℝ × ℝ → ℝ) (w : Ω) (z : ℝ × ℝ) :=
  heatWeight z * |U w z - V w z|

noncomputable def weightedNorm (U V : Ω → ℝ × ℝ → ℝ) (w : Ω) :=
  Real.sqrt (∫ z, weightedDiff U V w z ^ 2 ∂slab)

variable {U V H : Ω → ℝ × ℝ → ℝ} {h x α A : ℝ}

omit [IsProbabilityMeasure P] in
theorem boxErrorIntegrable (hh : 0 < h) (hu : h ≤ 1) (x : ℝ)
    (iu : Integrable (Function.uncurry U) (P.prod rectangle))
    (iH : Integrable (Function.uncurry H) (P.prod rectangle)) :
    Integrable (Function.uncurry (boxError h x U H)) (P.prod rectangle) := by
  have m : Measurable (fun p : Ω × ℝ × ℝ => ratio h x p.2) := by
    unfold ratio weight
    fun_prop
  refine (iu.abs.sub iH).bdd_mul (c := Real.exp (1/2)) m.aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae (ratioBound hh hu x)] with p hp
  exact (Real.norm_of_nonneg hp.1).trans_le hp.2.1

theorem linearSign (st : s ≤ t) (hh : 0 < h) (hu : h ≤ 1) (x : ℝ)
    (iv : Integrable (Function.uncurry V) (P.prod rectangle))
    (iH : Integrable (Function.uncurry H) (P.prod rectangle))
    (sign : ∀ᵐ z ∂rectangle, ∀ᵐ w ∂P, P[fun a => |V a z| | F t] w ≤ H w z) :
    ∀ᵐ w ∂P, P[fun a => ∫ z, boxError h x V H a z ∂rectangle | F s] w ≤ 0 := by
  apply rectangleSign st (boxErrorIntegrable hh hu x iv iH)
  filter_upwards [iv.prod_left_ae,iH.prod_left_ae,sign,ratioBound hh hu x] with z i j e p
  intro A hA
  have i' : Integrable (fun a => |V a z|) P := i.abs
  have j' : Integrable (fun a => H a z) P := j
  unfold boxError
  rw [integral_const_mul,integral_sub i'.integrableOn j'.integrableOn,
    ← setIntegral_condExp (F.le t) i' hA]
  exact mul_nonpos_of_nonneg_of_nonpos p.1 (sub_nonpos.mpr
    (integral_mono_ae integrable_condExp.integrableOn j'.integrableOn (ae_restrict_of_ae e)))

omit m in
theorem boxBound (hh : 0 < h) (hu : h ≤ 1) (w : Ω)
    (i : Integrable (boxError h x U H w) rectangle)
    (j : Integrable (boxError h x V H w) rectangle)
    (md : Measurable (weightedDiff U V w))
    (id : Integrable (fun z => weightedDiff U V w z ^ 2) slab) :
    (∫ z, boxError h x U H w z ∂rectangle) ≤
      (∫ z, boxError h x V H w z ∂rectangle) + boxFactor * weightedNorm U V w := by
  obtain ⟨d,p⟩ := boxCauchy md id
  refine (le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left p boxFactorPos.le)
    (∫ z, boxError h x V H w z ∂rectangle)))
  rw [← integral_const_mul,← integral_add j (d.const_mul _)]
  apply integral_mono_ae i (j.add (d.const_mul _))
  filter_upwards [ratioBound hh hu x] with z hz
  have r := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (U w z) (V w z)) hz.1
  have c := mul_le_mul_of_nonneg_right hz.2.2 (abs_nonneg (U w z - V w z))
  change ratio h x z * (|U w z|-H w z) ≤ ratio h x z * (|V w z|-H w z) +
    boxFactor * (heatWeight z * |U w z-V w z|)
  linarith

theorem linearToClock (st : s ≤ t) (hh : 0 < h) (hu : h ≤ 1)
    (ha : 1 < α) (pA : 0 < A) (x : ℝ)
    (iu : Integrable (Function.uncurry U) (P.prod rectangle))
    (iv : Integrable (Function.uncurry V) (P.prod rectangle))
    (iH : Integrable (Function.uncurry H) (P.prod rectangle))
    (id : ∀ᵐ w ∂P, Measurable (weightedDiff U V w) ∧
      Integrable (fun z => weightedDiff U V w z ^ 2) slab)
    (iD : Integrable (weightedNorm U V) P)
    {R : Ω → ℝ} (ir : Integrable R P) (pr : ∀ w, 0 ≤ R w)
    (sign : ∀ᵐ z ∂rectangle, ∀ᵐ w ∂P, P[fun a => |V a z| | F t] w ≤ H w z)
    (linear : ∀ᵐ w ∂P, P[weightedNorm U V | F s] w ≤ A * P[fun a => R a ^ (1/α) | F s] w) :
    ∀ᵐ w ∂P, max (P[fun a => ∫ z, boxError h x U H a z ∂rectangle | F s] w) 0 ≤
      (boxFactor * A) * P[R | F s] w ^ (1/α) := by
  have i := boxErrorIntegrable hh hu x iu iH
  have j := boxErrorIntegrable hh hu x iv iH
  let a (w) := ∫ z, boxError h x U H w z ∂rectangle
  let d (w) := ∫ z, boxError h x V H w z ∂rectangle
  have ia : Integrable a P := i.integral_prod_left
  have jd : Integrable d P := j.integral_prod_left
  have le : a ≤ᵐ[P] d + boxFactor • weightedNorm U V := by
    filter_upwards [i.prod_right_ae,j.prod_right_ae,id] with w iw jw dw
    exact boxBound hh hu w iw jw dw.1 dw.2
  have e := condExp_mono (m := F s) ia (jd.add (iD.smul boxFactor)) le
  filter_upwards [e,condExp_add jd (iD.smul boxFactor) (F s),
    condExp_smul (μ := P) boxFactor (weightedNorm U V) (F s),linearSign st hh hu x iv iH sign,
    linear,conditionalRoot (F := F) (s := s) ir pr ha,
    condExp_nonneg (m := F s) (ae_of_all P pr)] with w ew add sm nonpos bw cw p
  rw [add,Pi.add_apply,sm,Pi.smul_apply,smul_eq_mul] at ew
  change P[d | F s] w ≤ 0 at nonpos
  change 0 ≤ P[R | F s] w at p
  rw [mul_assoc]
  exact max_le ((ew.trans (add_le_of_nonpos_left nonpos)).trans
    (mul_le_mul_of_nonneg_left (bw.trans (mul_le_mul_of_nonneg_left cw pA.le)) boxFactorPos.le))
    (mul_nonneg boxFactorPos.le (mul_nonneg pA.le (Real.rpow_nonneg p _)))


variable {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {k γ b ρ : ℝ}
    {Φ : FiniteMeasure ℝ → ℝ}

noncomputable def differenceField (u v : Paths.Field Ω) (k h l x : ℝ) (w : Ω) (z : ℝ × ℝ) :=
  zoomHeight u h k l x w z - zoomHeight v h k l x w z

noncomputable def heatField (X Y : Paths.Process Ω) (k h l x : ℝ) (w : Ω) (p : ℝ × ℝ) :=
  ∫ z, heatKernel p.1 (p.2-z) ∂(zoomSigned (X l.toNNReal w) (Y l.toNNReal w) h k x).totalVariation

noncomputable def rawClock (u v : Paths.Field Ω) (α γ b k h l x : ℝ) :=
  slabIntegral (fun w => intensity α γ b (zoomHeight u h k l x w) (zoomHeight v h k l x w))

omit [IsProbabilityMeasure P] in
theorem rawClockIntegrable (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (ha : 1 < α)
    (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b) (hh : 0 < h) (k l x : ℝ)
    [IsFiniteMeasure P] :
    Integrable (rawClock u v α γ b k h l x) P ∧ ∀ w, 0 ≤ rawClock u v α γ b k h l x w := by
  have : SFinite slab := by unfold slab; infer_instance
  let f := zoomHeight u h k l x
  let g := zoomHeight v h k l x
  let R (w) := intensity α γ b (f w) (g w)
  have i : Measurable (Function.uncurry f) := zoomHeightMeasurable pu h k l x
  have j : Measurable (Function.uncurry g) := zoomHeightMeasurable pv h k l x
  have a : Measurable (fun p : Ω × ℝ × ℝ => heatKernel (4-2*p.2.1) p.2.2) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    · fun_prop
    · exact measurable_const
  have d := (i.pow_const γ).sub (j.pow_const γ)
  have z := (measurable_const (a := b)).min (d.div (i.sub j))
  have mR : Measurable (Function.uncurry R) := (a.pow_const α).mul
    ((continuous_abs.measurable.comp (d.sub (z.mul (i.sub j)))).pow_const α)
  let C := kernelFactor α γ b
  have p (w) : ∀ᵐ z ∂slab, 0 ≤ R w z ∧ R w z ≤ envelope C z := by
    filter_upwards [clockEnvelope (f := f w) (g := g w)
      (fun p => by unfold f zoomHeight height; positivity)
      (fun p => by unfold g zoomHeight height; positivity) hb ha hg hg'] with q e
    exact ⟨e.1,e.2.trans (mul_le_of_le_one_right
      (mul_nonneg (kernelFactorPos α γ hb).le (heatKernel_nonneg _ _)) (min_le_left _ _))⟩
  have pos (w) : 0 ≤ slabIntegral R w := integral_nonneg_of_ae ((p w).mono fun _ e => e.1)
  refine ⟨(integrable_const (∫ q, envelope C q ∂slab)).mono'
    (mR.stronglyMeasurable.integral_prod_right' (ν := slab)).aestronglyMeasurable ?_,pos⟩
  filter_upwards with w
  exact (Real.norm_of_nonneg (pos w)).trans_le (integral_mono_of_nonneg
    ((p w).mono fun _ e => e.1) (envelopeIntegrable C) ((p w).mono fun _ e => e.2))

/-- The auxiliary linear field enters only through its two comparison properties,
not through an inequality about the local error or a statement of uniqueness. -/
noncomputable def linearWitness (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (U H : Ω → ℝ × ℝ → ℝ) (R : Ω → ℝ) (s t : ℝ≥0) (α A : ℝ) : Prop :=
  Integrable (Function.uncurry U) (P.prod rectangle) ∧
  Integrable (Function.uncurry H) (P.prod rectangle) ∧
  ∃ V : Ω → ℝ × ℝ → ℝ, Integrable (Function.uncurry V) (P.prod rectangle) ∧
    (∀ᵐ w ∂P, Measurable (weightedDiff U V w) ∧
      Integrable (fun z => weightedDiff U V w z ^ 2) slab) ∧
    Integrable (weightedNorm U V) P ∧
    (∀ᵐ z ∂rectangle, ∀ᵐ w ∂P, P[fun a => |V a z| | F t] w ≤ H w z) ∧
    (∀ᵐ w ∂P, P[weightedNorm U V | F s] w ≤ A * P[fun a => R a ^ (1/α) | F s] w)

noncomputable def linearInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (α γ b k : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ n, ∀ᵐ l ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x,
    linearWitness P F (differenceField u v k (scale n) l x)
      (heatField X Y k (scale n) l x) (rawClock u v α γ b k (scale n) l x)
      (l-400*scale n).toNNReal l.toNNReal α A

theorem clockFromSections (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v)
    (ha : 1 < α) (hg : 1/α ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (ei : ∀ n, ∀ᵐ l ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x,
      E n l x =ᵐ[P] P[rawError X Y u v l (scale n) k x | F (l-400*scale n).toNNReal])
    (lin : linearInput P F X Y u v α γ b k) :
    clockInput P F u v α γ b k E := by
  obtain ⟨A,pA,hA⟩ := lin
  refine ⟨boxFactor*A,mul_pos boxFactorPos pA,fun n => ?_⟩
  filter_upwards [ei n,hA n] with l el hl
  filter_upwards [el,hl] with x ex hx
  obtain ⟨iu,iH,V,iv,id,iD,sign,le⟩ := hx
  have hh := scalePos n
  have hu : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have γp := (one_div_pos.mpr (zero_lt_one.trans ha)).trans_le hg
  obtain ⟨ir,pr⟩ := rawClockIntegrable (P := P) pu pv ha γp hg' hb hh k l x
  have st : (l-400*scale n).toNNReal ≤ l.toNNReal := Real.toNNReal_mono (by linarith)
  let U := differenceField u v k (scale n) l x
  let H := heatField X Y k (scale n) l x
  have a : rawError X Y u v l (scale n) k x =ᵐ[P]
      (fun w => ∫ z, boxError (scale n) x U H w z ∂rectangle) := by
    filter_upwards [(boxErrorIntegrable hh hu x iu iH).prod_right_ae] with w i
    exact (integral_prod (boxError (scale n) x U H w) i).symm
  have ae := ex.trans (condExp_congr_ae (m := F (l-400*scale n).toNNReal) a)
  filter_upwards [ae,linearToClock st hh hu ha pA x iu iv iH id iD ir pr sign le] with w ew b
  rw [ew]
  exact b

theorem clockFromLinear (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v)
    (ha : 1 < α) (hg : 1/α ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (ei : errorInput P F X Y u v k E)
    (lin : linearInput P F X Y u v α γ b k) :
    clockInput P F u v α γ b k E :=
  clockFromSections pu pv ha hg hg' hb (fun n => (ei n).2) lin

theorem criticalFromLinear (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hμ : μ ≠ 0) (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (dim : 1 - 2 * ρ ≤ (3 - α) / (α * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (rx : restartInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ)
    (ry : restartInput P F Φ Y (SHEClosed.Joint.scaling α γ) ρ)
    (wx : weightFamily P X (SHEClosed.Joint.scaling α γ) ρ)
    (wy : weightFamily P Y (SHEClosed.Joint.scaling α γ) ρ)
    (E : ℕ → ℝ → ℝ → Ω → ℝ)
    (ei : errorInput P F X Y u v (SHEClosed.Joint.scaling α γ) E)
    (hb : 0 < b)
    (lin : linearInput P F X Y u v α γ b (SHEClosed.Joint.scaling α γ))
    (offX : offInput P X (SHEClosed.Joint.scaling α γ) E)
    (offY : offInput P Y (SHEClosed.Joint.scaling α γ) E)
    (rigid : rigidityInput P F Φ X Y u v γ (SHEClosed.Joint.scaling α γ) ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w :=
  criticalFromMarginals ha ha' hg hg' hr hr' hμ px py dim mΦ dom mx my vx vy rx ry wx wy E ei
    (localFromClock px py ha hg hg' hb mΦ dom rx ry wx wy
      (clockFromLinear px.predictable py.predictable ha hg hg' hb ei lin) offX offY rigid)

end CriticalGeometry
