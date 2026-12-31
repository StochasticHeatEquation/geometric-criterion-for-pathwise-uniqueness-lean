import CriticalGeometry
import Joint.Density
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ : ℝ} {μ : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

omit [IsProbabilityMeasure P] in
theorem rightOfPath (path : Paths.PathData P F α μ X u) :
    ∀ᵐ w ∂P, ∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt (fun s : ℝ => X s.toNNReal w) (Ioi t) t := by
  filter_upwards [path.cadlag] with w hw
  intro t ht
  apply (hw.isRightContinuous t.toNNReal).comp (show ContinuousWithinAt Real.toNNReal (Ioi t) t by fun_prop)
  intro s hs
  change (t.toNNReal : ℝ) < s.toNNReal
  rwa [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (ht.trans (le_of_lt hs))]

/-- The closed-set estimate is needed only for a single jointly measurable
representative. All continuous versions then agree simultaneously in space. -/
theorem fixedBoundary (path : Paths.PathData P F α μ X u)
    {T ρ C M : ℝ} (ht : 0 < T) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hc : 0 ≤ C) (V : ℝ → ℝ) (hv : ∀ x, V x ≤ M)
    (geometry : ∀ w : Ω → ℝ → ℝ≥0,
      Measurable (fun z : Ω × ℝ => w z.1 z.2) → (∀ o, Continuous (w o)) →
      (∀ᵐ o ∂P, (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure (w o)) →
      (∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
        P.real {o | (frontier {y | (w o y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty} ≤
          C * (r ^ 2 / T) ^ ρ * V x) ∧
      ∃ B : Ω → Measure ℝ, Measurable B ∧
        (∀ᵐ o ∂P, IsLocallyFiniteMeasure (B o) ∧
          (B o).support = frontier {y | (w o y : ℝ) = 0}) ∧
        ∀ s : ℝ, 0 < s → s < 1 - 2 * ρ → ∀ a b : ℝ, ∀ᵐ o ∂P,
          (∫⁻ x in Icc a b, ∫⁻ y in Icc a b, (edist x y ^ s)⁻¹ ∂B o ∂B o) < ∞) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  obtain ⟨w,hw,cw,ew⟩ := SHEClosed.Joint.continuous_slice path T ht
  obtain ⟨hit,B,hb,supp,en⟩ := geometry w hw cw ew
  filter_upwards [ew, frontierDimension P (fun o y => w o y) B hb hr hr' ht hc V hv hit supp en]
    with o e h
  refine ⟨⟨w o,cw o,e⟩,?_⟩
  intro z hz he
  rw [Paths.density_unique hz (cw o) (he.symm.trans e)]
  exact h

theorem heatScale {h : ℝ} (hh : 0 < h) (y : ℝ) :
    heatKernel 1 (y / Real.sqrt h) = Real.sqrt h * heatKernel h y := by
  simp only [heatKernel, ite_eq_left hh, ite_eq_left zero_lt_one, mul_one,
    div_pow, Real.sq_sqrt hh.le, Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity)]
  rw [show -(y ^ 2 / h) / 2 = -(y ^ 2) / (2 * h) by ring]
  have hs := (Real.sqrt_pos.mpr hh).ne'
  field_simp

noncomputable def zoomAtZero (ν : FiniteMeasure ℝ) (h k : ℝ) : Measure ℝ :=
  ENNReal.ofReal (h ^ (-k - 1/2)) • (ν : Measure ℝ).map (fun y => y / Real.sqrt h)

theorem zoomReturn (ν : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (k : ℝ) :
    (∫ y, heatKernel 1 y ∂zoomAtZero ν h k) = h ^ (-k) * HeatStart.evolve ν h 0 := by
  have hc := continuous_heatKernel (show (0 : ℝ) < 1 by norm_num)
  rw [zoomAtZero, integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hh.le _),
      smul_eq_mul, integral_map (by fun_prop) hc.aestronglyMeasurable]
  simp only [heatScale hh, integral_const_mul, HeatStart.evolve, zero_sub, heatKernel_neg]
  rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hh, sub_add_cancel]

noncomputable def returnTest (z : ℝ) := z * Real.exp (-z)

theorem continuousReturn {h : ℝ} (hh : 0 < h) (k : ℝ) :
    (Continuous fun ν : FiniteMeasure ℝ => returnTest (h ^ (-k) * HeatStart.evolve ν h 0)) ∧
    Measurable fun ν : FiniteMeasure ℝ => returnTest (h ^ (-k) * HeatStart.evolve ν h 0) := by
  let g := BoundedContinuousFunction.mkOfBound
    (⟨fun x : ℝ => heatKernel h (0-x),
      (continuous_heatKernel hh).comp (continuous_const.sub continuous_id)⟩ : C(ℝ,ℝ))
    (heatKernel h 0) (by
      intro x y
      rw [Real.dist_eq,abs_le]
      change -_ ≤ heatKernel h (0-x) - heatKernel h (0-y) ∧
        heatKernel h (0-x) - heatKernel h (0-y) ≤ _
      constructor <;> linarith [heatKernel_nonneg h (0-x), heatKernel_nonneg h (0-y),
        heatKernel_le_at_zero hh (0-x), heatKernel_le_at_zero hh (0-y)])
  have c : Continuous fun ν : FiniteMeasure ℝ => HeatStart.evolve ν h 0 :=
    FiniteMeasure.continuous_integral g
  have t := (continuous_const (y := h ^ (-k))).mul c
  exact ⟨t.mul (Real.continuous_exp.comp t.neg), by
    have m1 : Measurable fun ν : FiniteMeasure ℝ => HeatStart.evolve ν h 0 :=
      SHEClosed.Conditional.pairing_measurable g
    have m2 := (measurable_const (a := h ^ (-k))).mul m1
    exact m2.mul (Real.measurable_exp.comp m2.neg)⟩

omit [IsProbabilityMeasure P] in
theorem returnIdentification
    (path : Paths.PathData P F α (⟨Measure.dirac 0, inferInstance⟩ : FiniteMeasure ℝ) X u)
    {ρ σ c C d D : ℝ} (hc : 0 < c) (hd : 0 < d)
    (Q : ℝ → Measure (FiniteMeasure ℝ))
    (restart : ∀ᶠ h in 𝓝[>] (0 : ℝ), P.map (X (1-h).toNNReal) = Q h)
    (ret : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let z := ∫ w, returnTest (h ^ (-SHEClosed.Joint.scaling α γ) *
        HeatStart.evolve (X (1-h).toNNReal w) h 0) ∂P
      c * h ^ ρ ≤ z ∧ z ≤ C * h ^ ρ)
    (spec : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let z := ∫ ν, returnTest (∫ y, heatKernel 1 y ∂zoomAtZero ν h
        (SHEClosed.Joint.scaling α γ)) ∂Q h
      d * h ^ σ ≤ z ∧ z ≤ D * h ^ σ) : ρ = σ := by
  refine returnUnique (f := fun h => ∫ w, returnTest (h ^ (-SHEClosed.Joint.scaling α γ) *
    HeatStart.evolve (X (1-h).toNNReal w) h 0) ∂P) (C := C) (D := D) hc hd ret ?_
  filter_upwards [restart, spec, self_mem_nhdsWithin] with h eq hs (hp : 0 < h)
  simp only [zoomReturn _ hp, ← eq, integral_map_of_stronglyMeasurable
    (show Measurable (X (1-h).toNNReal) from path.adapted.measurable) (continuousReturn hp (SHEClosed.Joint.scaling α γ)).2.stronglyMeasurable] at hs
  exact hs


theorem quadraticBound {a b z : ℝ} (ha : 0 ≤ a)
    (h : ∀ q : ℚ, 2 * q * z ≤ (q : ℝ)^2 * a + b) : z ≤ Real.sqrt (a*b) := by
  have allR (t : ℝ) : 2 * t * z ≤ t^2 * a + b :=
    Rat.denseRange_cast.induction_on (p := fun s : ℝ => 2*s*z ≤ s^2*a+b)
      t (isClosed_le (by fun_prop) (by fun_prop)) h
  by_cases hz : z ≤ 0
  · exact hz.trans (Real.sqrt_nonneg _)
  rcases ha.eq_or_lt with rfl|hp
  · have k := allR ((b+1)/(2*z))
    rw [mul_zero,zero_add, mul_comm 2, mul_assoc, div_mul_cancel₀ _ (by linarith)] at k
    linarith
  have k := allR (z/a)
  field_simp at k
  exact Real.le_sqrt_of_sq_le (by linarith)

omit [IsProbabilityMeasure P] in
theorem affinityIntegrable {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (pf : 0 ≤ᵐ[P] f) (pg : 0 ≤ᵐ[P] g) :
    Integrable (fun w => Real.sqrt (f w * g w)) P := by
  apply (hf.add hg).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable))
  filter_upwards [pf,pg] with w af ag
  change 0 ≤ f w at af
  change 0 ≤ g w at ag
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg af ag, by
    simp only [Pi.add_apply, Pi.mul_apply]; nlinarith [mul_nonneg af ag]⟩

omit [IsProbabilityMeasure P] in
theorem conditionalAffinity {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (pf : 0 ≤ᵐ[P] f) (pg : 0 ≤ᵐ[P] g) (m' : MeasurableSpace Ω) :
    P[fun w => Real.sqrt (f w * g w) | m'] ≤ᵐ[P]
      fun w => Real.sqrt (P[f | m'] w * P[g | m'] w) := by
  let : MeasurableSpace Ω := m
  let z := fun w => Real.sqrt (f w * g w)
  have iz := affinityIntegrable hf hg pf pg
  have step (t : ℝ) : ∀ᵐ w ∂P, 2*t*P[z | m'] w ≤ t^2*P[f | m'] w + P[g | m'] w := by
    have le : (2*t) • z ≤ᵐ[P] (t^2) • f + g := by
      filter_upwards [pf,pg] with w af ag
      change 0 ≤ f w at af
      change 0 ≤ g w at ag
      change 2*t*Real.sqrt (f w*g w) ≤ t^2*f w + g w
      rw [Real.sqrt_mul af]
      nlinarith [sq_nonneg (t*Real.sqrt (f w) - Real.sqrt (g w)),
        congrArg (fun x => t^2*x) (Real.sq_sqrt af), Real.sq_sqrt ag]
    filter_upwards [condExp_mono (m := m') (iz.smul (2*t)) ((hf.smul (t^2)).add hg) le,
      condExp_smul (μ := P) (2*t) z m', condExp_smul (μ := P) (t^2) f m',
      condExp_add (hf.smul (t^2)) hg m'] with w l e1 e2 e3
    rw [e1,e3,Pi.add_apply,e2] at l
    exact l
  filter_upwards [condExp_nonneg (m := m') pf, ae_all_iff.mpr fun q : ℚ => step q]
    with w hw hq
  exact quadraticBound hw hq


/-- One zoom step. The two marginal identities refer to the same past. -/
theorem zoomDefect {f g a b : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (ha : Integrable a P) (hb : Integrable b P)
    (pf : 0 ≤ᵐ[P] f) (pg : 0 ≤ᵐ[P] g) (pa : 0 ≤ᵐ[P] a) (pb : 0 ≤ᵐ[P] b)
    (t : ℝ≥0) {h ρ : ℝ} (hh : 0 < h)
    (ef : P[f | F t] =ᵐ[P] fun w => (h / (402*h)) ^ ρ * a w)
    (eg : P[g | F t] =ᵐ[P] fun w => (h / (402*h)) ^ ρ * b w) :
    let z := fun w => Real.sqrt (f w * g w)
    let Z := fun w => Real.sqrt (a w * b w)
    let D := fun w => Z w - (402 : ℝ)^ρ * P[z | F t] w
    Integrable D P ∧ (0 ≤ᵐ[P] D) ∧
      (∫ w, D w ∂P) / h ^ ρ = (402 : ℝ)^ρ *
        ((402*h) ^ (-ρ) * (∫ w, Z w ∂P) - h ^ (-ρ) * (∫ w, z w ∂P)) := by
  intro z Z D
  have c : 0 < (402 : ℝ)^ρ := by positivity
  have r : (h / (402*h)) ^ ρ = ((402 : ℝ)^ρ)⁻¹ := by
    rw [show h/(402*h) = (402 : ℝ)⁻¹ by field_simp, Real.inv_rpow (by norm_num)]
  have iZ : Integrable Z P := affinityIntegrable ha hb pa pb
  have ie : Integrable (P[z | F t]) P := integrable_condExp
  refine ⟨iZ.sub (ie.const_mul _), ?_, ?_⟩
  · filter_upwards [conditionalAffinity hf hg pf pg (F t), ef, eg] with w hw ea eb
    change P[z | F t] w ≤ Real.sqrt (P[f | F t] w * P[g | F t] w) at hw
    rw [ea,eb,r,mul_mul_mul_comm,Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (by positivity)] at hw
    exact sub_nonneg.mpr ((le_inv_mul_iff₀ c).mp hw)
  · unfold D
    rw [integral_sub iZ (ie.const_mul _), integral_const_mul, integral_condExp (F.le t),
      Real.rpow_neg (by positivity), Real.rpow_neg hh.le,
      Real.mul_rpow (by norm_num) hh.le]
    have hp := (Real.rpow_pos_of_pos hh ρ).ne'
    field_simp


open ProbabilityTheory
open scoped BoundedContinuousFunction

noncomputable def weightTest : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨weight, by unfold weight; fun_prop⟩ 1 (by
    intro x y
    have h (z : ℝ) : 0 ≤ weight z ∧ weight z ≤ 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))⟩
    rw [Real.dist_eq,abs_le]
    change -1 ≤ weight x - weight y ∧ weight x - weight y ≤ 1
    constructor <;> linarith [h x,h y])

theorem weightTangent (x y : ℝ) :
    weight y ≤ weight x * Real.exp ((-x / Real.sqrt (1+x^2)) * (y-x)) := by
  let a := Real.sqrt (1+x^2)
  let b := Real.sqrt (1+y^2)
  have ha : 0 < a := by unfold a; positivity
  have aa : a^2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have bb : b^2 = 1+y^2 := Real.sq_sqrt (by positivity)
  have ab : 1+x*y ≤ a*b := by
    have L : (1+x*y)^2 ≤ (a*b)^2 := by rw [mul_pow,aa,bb]; nlinarith [sq_nonneg (x-y)]
    exact (le_abs_self _).trans ((sq_le_sq.mp L).trans_eq (abs_of_nonneg
      (mul_nonneg ha.le (Real.sqrt_nonneg _))))
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  change -b ≤ -a + -x/a*(y-x)
  field_simp
  linarith

theorem weightHeat {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Mild.heat weightTest t x ≤ Real.exp (t/2) * weight x := by
  let q := -x / Real.sqrt (1+x^2) * Real.sqrt t
  have q2 : q^2 ≤ t := by
    unfold q
    rw [mul_pow,div_pow,neg_sq,Real.sq_sqrt ht,Real.sq_sqrt (by positivity)]
    exact mul_le_of_le_one_left ht ((div_le_one (by positivity)).mpr (by linarith))
  have wp : 0 ≤ weight x := (Real.exp_pos _).le
  have ie : Integrable (fun z => Real.exp (q*z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  have eq : (∫ z, Real.exp (q*z) ∂gaussianReal 0 1) = Real.exp (q^2/2) := by
    change mgf (fun z => z) (gaussianReal 0 1) q = _
    rw [mgf_fun_id_gaussianReal]
    simp
  have le (z : ℝ) : weightTest (Real.sqrt t*z+x) ≤ weight x * Real.exp (q*z) := by
    simpa [q, mul_assoc, weightTest] using weightTangent x (Real.sqrt t*z+x)
  have iw : Integrable (fun z => weightTest (Real.sqrt t*z+x)) (gaussianReal 0 1) :=
    (ie.const_mul (weight x)).mono'
      (weightTest.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (show 0 ≤ weightTest _ from (Real.exp_pos _).le)]
        exact le z)
  refine (integral_mono iw (ie.const_mul (weight x)) le).trans ?_
  rw [integral_const_mul,eq,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) wp


noncomputable def heatGap (t : ℝ) (ν ξ : FiniteMeasure ℝ) : ℝ :=
  ∫ x, Mild.heat weightTest t x ∂((ν : Measure ℝ).toSignedMeasure -
    (ξ : Measure ℝ).toSignedMeasure).totalVariation

theorem heatGapBound {t : ℝ} (ht : 0 ≤ t) (ν ξ : FiniteMeasure ℝ) :
    0 ≤ heatGap t ν ξ ∧ heatGap t ν ξ ≤ Real.exp (t/2) * gap ν ξ := by
  let σ := ((ν : Measure ℝ).toSignedMeasure - (ξ : Measure ℝ).toSignedMeasure).totalVariation
  have iw : Integrable weight σ := weightTest.integrable σ
  have nonneg (x) : 0 ≤ Mild.heat weightTest t x :=
    integral_nonneg fun z => (Real.exp_pos _).le
  refine ⟨integral_nonneg nonneg, ?_⟩
  unfold gap
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ nonneg) (iw.const_mul _)
    (ae_of_all _ (weightHeat ht))

omit [IsProbabilityMeasure P] in
theorem signedComparison {f g : Ω → ℝ → FiniteMeasure ℝ} {k s : ℝ} {n : ℕ}
    (E : ℕ → ℝ → ℝ → Ω → ℝ)
    (ig : Integrable (fun w => gap (f w s) (g w s)) P)
    (it : IntegrableOn (fun r => meanGap P f g (s+scale n*r)) (Icc (0 : ℝ) 1))
    (ih : IntegrableOn (fun r => ∫ w, heatGap (scale n*r) (f w s) (g w s) ∂P)
      (Icc (0 : ℝ) 1))
    (ij : Integrable (fun x => weight x * ∫ w, E n s x w ∂P))
    (iu : Integrable (fun x => weight x * ∫ w, max (E n s x w) 0 ∂P))
    (ie : ∀ᵐ x, Integrable (E n s x) P)
    (identity : (∫ r in Icc (0 : ℝ) 1, meanGap P f g (s + scale n*r) -
        ∫ w, heatGap (scale n*r) (f w s) (g w s) ∂P) =
        scale n ^ k * ∫ x, weight x * ∫ w, E n s x w ∂P) :
    (∫ r in Icc (0 : ℝ) 1, meanGap P f g (s + scale n*r) -
      Real.exp (scale n*r/2) * meanGap P f g s) ≤ scale n ^ k * spatialError P E n s := by
  have hn : 0 < scale n := by unfold scale; positivity
  refine weightedComparison hn it ih ij ?_ identity iu ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hp := mul_nonneg hn.le hr.1
    unfold meanGap
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun w => (heatGapBound hp _ _).1)
      (ig.const_mul _) (ae_of_all _ fun w => (heatGapBound hp _ _).2)
  filter_upwards [ie] with x hx
  exact mul_le_mul_of_nonneg_left
    (integral_mono hx hx.pos_part (fun _ => le_max_left _ _))
    (Real.exp_pos _).le

/- Countably many deterministic good times avoid any joint measurability
requirement on the coincidence set of potentially non-completed versions. -/
omit [IsProbabilityMeasure P] in
theorem denseAgreement {f g : Ω → ℝ → FiniteMeasure ℝ}
    (right : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ContinuousWithinAt (f w) (Ioi t) t ∧
      ContinuousWithinAt (g w) (Ioi t) t)
    (eq : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ w ∂P, f w t = g w t) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → f w t = g w t := by
  have good (a b : ℚ) : ∀ᵐ w ∂P, 0 < a → a < b →
      ∃ t ∈ Ioo (a : ℝ) b, f w t = g w t := by
    by_cases h : 0 < a ∧ a < b
    · have ha : 0 < (a : ℝ) := by exact_mod_cast h.1
      have hab : (a : ℝ) < b := by exact_mod_cast h.2
      obtain ⟨t,ht,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
        (ae_restrict_of_ae_restrict_of_subset (fun _ hu => ha.trans hu.1) eq)
      exact he.mono fun _ hw _ _ => ⟨t,ht,hw⟩
    exact ae_of_all _ fun _ ha hab => (h ⟨ha,hab⟩).elim
  filter_upwards [right,ae_all_iff.mpr fun a => ae_all_iff.mpr (good a)] with w hw hg
  intro t ht
  refine tendsto_nhds_unique_of_frequently_eq (hw t ht).1 (hw t ht).2 ?_
  intro h
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨a,ta,au⟩ := exists_rat_btwn (show t < u from hu)
  obtain ⟨b,ab,bu⟩ := exists_rat_btwn au
  have ha : 0 < (a : ℝ) := ht.trans_lt ta
  obtain ⟨s,hsi,e⟩ := hg a b (by exact_mod_cast ha) (by exact_mod_cast ab)
  exact hs ⟨ta.trans hsi.1,hsi.2.trans bu⟩ e


noncomputable def affinity (P : Measure Ω) (h ρ : ℝ) (a b : Ω → ℝ) :=
  h ^ (-ρ) * ∫ w, Real.sqrt (a w * b w) ∂P

noncomputable def defect (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (t : ℝ≥0) (ρ : ℝ) (f g a b : Ω → ℝ) (w : Ω) :=
  Real.sqrt (a w * b w) - (402 : ℝ)^ρ *
    P[fun u => Real.sqrt (f u * g u) | F t] w

theorem localStep {f g a b U V E : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (ha : Integrable a P) (hb : Integrable b P)
    (pf : 0 ≤ᵐ[P] f) (pg : 0 ≤ᵐ[P] g) (pa : 0 ≤ᵐ[P] a) (pb : 0 ≤ᵐ[P] b)
    (t : ℝ≥0) {h ρ ε K C : ℝ} (hh : 0 < h) (he : 0 < ε)
    (ef : P[f | F t] =ᵐ[P] fun w => (h / (402*h)) ^ ρ * a w)
    (eg : P[g | F t] =ᵐ[P] fun w => (h / (402*h)) ^ ρ * b w)
    (iu : Integrable U P) (iv : Integrable V P)
    (hu : (∫ w, U w ∂P) ≤ C*h^ρ) (hv : (∫ w, V w ∂P) ≤ C*h^ρ)
    (localEst : ∀ᵐ w ∂P, max (E w) 0 ≤ ε*(U w + V w) + K*defect P F t ρ f g a b w) :
    affinity P h ρ f g ≤ affinity P (402*h) ρ a b ∧
    (∫ w, max (E w) 0 ∂P) ≤ ε*(2*C)*h^ρ +
      K * ((402:ℝ)^ρ * (affinity P (402*h) ρ a b - affinity P h ρ f g) * h^ρ) := by
  obtain ⟨id',pd,eq⟩ := zoomDefect hf hg ha hb pf pg pa pb t hh ef eg
  have hp : 0 < h^ρ := by positivity
  have hc : 0 < (402:ℝ)^ρ := by positivity
  have d : (∫ w, defect P F t ρ f g a b w ∂P) =
      (402:ℝ)^ρ * (affinity P (402*h) ρ a b - affinity P h ρ f g) * h^ρ :=
    (div_eq_iff hp.ne').mp eq
  have nonneg := integral_nonneg_of_ae pd
  change 0 ≤ ∫ w, defect P F t ρ f g a b w ∂P at nonneg
  rw [d] at nonneg
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left nonneg hp) hc), ?_⟩
  have iD : Integrable (defect P F t ρ f g a b) P := id'
  have h := integral_mono_of_nonneg (ae_of_all P fun w => le_max_right (E w) 0)
    (((iu.add iv).const_mul ε).add (iD.const_mul K)) localEst
  rw [integral_add' ((iu.add iv).const_mul ε) (iD.const_mul K), integral_const_mul,
    integral_const_mul, d] at h
  simp only [Pi.add_apply, integral_add iu iv] at h
  linarith [mul_le_mul_of_nonneg_left (add_le_add hu hv) he.le]


noncomputable def truncatedSlope (γ b x y : ℝ) :=
  min b ((x ^ γ - y ^ γ) / (x-y))

theorem residualOrdered {x y b γ : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hb : 0 < b) (hg : 0 < γ) (hg' : γ < 1) :
    0 ≤ truncatedSlope γ b x y ∧ truncatedSlope γ b x y ≤ b ∧
    |x^γ - y^γ - truncatedSlope γ b x y * (x-y)| ≤
      (if 0 < x ∧ x ≤ b^(-1/(1-γ)) then (x-y)^γ else 0) := by
  have hx := hy.trans_lt hxy
  have hd := sub_pos.mpr hxy
  have hs : 0 ≤ (x^γ-y^γ)/(x-y) :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hxy.le hg.le)) hd.le
  have le : truncatedSlope γ b x y ≤ (x^γ-y^γ)/(x-y) := min_le_right _ _
  have nn : 0 ≤ truncatedSlope γ b x y := le_min hb.le hs
  refine ⟨nn,min_le_left _ _,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd).mp le))]
  split
  · have h := Real.rpow_add_le_add_rpow hd.le hy hg.le hg'.le
    rw [sub_add_cancel] at h
    linarith [mul_nonneg nn hd.le]
  next h =>
    have above : b^(-1/(1-γ)) ≤ x := le_of_not_ge fun h' => h ⟨hx,h'⟩
    have sx : x^(γ-1) ≤ b := by
      have k := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hb _) above
        (sub_nonpos.mpr hg'.le)
      rw [← Real.rpow_mul hb.le, show -1/(1-γ)*(γ-1) = 1 by
        rw [div_mul_eq_mul_div,div_eq_iff (by linarith : 1-γ ≠ 0)]; ring,
        Real.rpow_one] at k
      exact k
    have sy : y*x^(γ-1) ≤ y^γ := by
      rcases hy.eq_or_lt with rfl|p
      · simp [Real.zero_rpow hg.ne']
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos p hxy.le (sub_nonpos.mpr hg'.le)) hy).trans_eq ?_
      rw [Real.rpow_sub_one p.ne',mul_div_cancel₀ _ p.ne']
    have sx' : x*x^(γ-1) = x^γ := by
      rw [Real.rpow_sub_one hx.ne',mul_div_cancel₀ _ hx.ne']
    have cap : (x^γ-y^γ)/(x-y) ≤ b :=
      (div_le_iff₀ hd).mpr (by linarith [mul_le_mul_of_nonneg_right sx hd.le])
    rw [truncatedSlope,min_eq_right cap,div_mul_cancel₀ _ hd.ne',sub_self]

theorem truncatedResidual {x y b γ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 < b) (hg : 0 < γ) (hg' : γ < 1) :
    0 ≤ truncatedSlope γ b x y ∧ truncatedSlope γ b x y ≤ b ∧
    |x^γ - y^γ - truncatedSlope γ b x y * (x-y)| ≤
      (if 0 < max x y ∧ max x y ≤ b^(-1/(1-γ)) then |x-y|^γ else 0) := by
  rcases lt_trichotomy y x with h|rfl|h
  · rw [max_eq_left h.le,abs_of_pos (sub_pos.mpr h)]
    exact residualOrdered hy h hb hg hg'
  · simp [truncatedSlope,hb.le,Real.zero_rpow hg.ne']
  have eq : truncatedSlope γ b x y = truncatedSlope γ b y x := by
    unfold truncatedSlope
    rw [← neg_sub (y^γ), ← neg_sub y, neg_div_neg_eq]
  rw [eq, max_eq_right h.le,abs_sub_comm x y,abs_of_pos (sub_pos.mpr h),
    show x^γ-y^γ-truncatedSlope γ b y x*(x-y) =
      -(y^γ-x^γ-truncatedSlope γ b y x*(y-x)) by ring,abs_neg]
  exact residualOrdered hx h hb hg hg'


noncomputable def realPath (X : Paths.Process Ω) (w : Ω) (t : ℝ) := X t.toNNReal w

/- A pairwise analytic implication. The stochastic comparison and zoom estimates
are inputs for the given common start and filtration. -/
set_option linter.unusedSectionVars false in -- retain the probability-law hypothesis
theorem signedCollapse {ρ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (_hr : 0 < ρ) (_hr' : ρ < 1/2)
    (_hμ : μ ≠ 0) (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (dim : 1 - 2 * ρ ≤ (3 - α) / (α * (1 - γ)) - 1)
    (ig : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      Integrable (fun w => gap (X t.toNNReal w) (Y t.toNNReal w)) P)
    (loc : LocallyIntegrableOn (meanGap P (realPath X) (realPath Y)) (Ioi 0))
    (initial : Tendsto (meanGap P (realPath X) (realPath Y)) (𝓝[>] 0) (𝓝 0))
    (E : ℕ → ℝ → ℝ → Ω → ℝ)
    (signed : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ n in atTop,
      ∀ᵐ s ∂volume.restrict (Icc a b),
        let G := meanGap P (realPath X) (realPath Y)
        let H := fun r => ∫ w, heatGap (scale n*r) (X s.toNNReal w) (Y s.toNNReal w) ∂P
        let J := fun x => weight x * ∫ w, E n s x w ∂P
        IntegrableOn (fun r => G (s+scale n*r)) (Icc (0 : ℝ) 1) ∧
        IntegrableOn H (Icc (0 : ℝ) 1) ∧ Integrable J ∧
        Integrable (fun x => weight x * ∫ w, max (E n s x w) 0 ∂P) ∧
        (∀ᵐ x, Integrable (E n s x) P) ∧
        (∫ r in Icc (0 : ℝ) 1, G (s+scale n*r) - H r) =
          scale n ^ SHEClosed.Joint.scaling α γ * ∫ x, J x)
    (zoom : ∀ a b : ℝ, 0 < a → a < b →
      ∃ (D : ℕ → ℝ → ℝ → ℝ) (B : ℕ → ℝ → ℝ) (C : ℝ), 0 < C ∧
        (∀ n, IntegrableOn (B n) (Icc a (b+2))) ∧
        (∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), 0 ≤ B n l) ∧
        (∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), B (n+1) l ≤ B n l) ∧
        (∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Icc a b),
          (∫ x, weight x * D n s x) / scale n ^ ρ = (402 : ℝ) ^ ρ *
            (B n (s + 2 * scale n) - B (n+1) (s + 2 * scale n))) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
          IntegrableOn (fun s => ∫ x, weight x * D n s x) (Icc a b) ∧
          AEStronglyMeasurable (spatialError P E n) (volume.restrict (Icc a b)) ∧
          ∀ᵐ s ∂volume.restrict (Icc a b), Integrable (fun x => weight x * D n s x) ∧
            AEStronglyMeasurable (fun x => weight x * ∫ w, max (E n s x w) 0 ∂P) volume ∧
            ∀ᵐ x, (∫ w, max (E n s x w) 0 ∂P) ≤ ε * C * scale n ^ ρ + K * D n s x) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  let f := realPath X
  let g := realPath Y
  have hp : ∀ n, 0 < scale n := by intro n; unfold scale; positivity
  have ht : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have pos (s) : 0 ≤ meanGap P f g s := integral_nonneg fun _ => gap_nonneg _ _
  have zero : ∀ᵐ s ∂volume.restrict (Ioi 0), meanGap P f g s = 0 := by
    refine positiveTimeCover fun a b a0 ab =>
      distributionZeroOn loc pos initial
        (criticalDistribution loc hp ht ((threshold ha ha' hg hg').mp dim) ?_) a0 ab
    intro a b ha hab
    rcases hab.eq_or_lt with rfl|lt
    · exact ⟨fun _ _ => 0, by simp, by simp⟩
    obtain ⟨D, B, C, hc, ib, pb, mono, ident, est⟩ := zoom a b ha lt
    obtain ⟨M, hm, hp', tel⟩ := defectTransport (D := fun n s => ∫ x, weight x * D n s x)
      lt.le ib pb mono ident
    obtain ⟨i,small⟩ := spatialToTime hc hm hp' tel est
    refine ⟨spatialError P E, small, ?_⟩
    filter_upwards [i, signed a b ha lt] with n hi hn
    refine ⟨hi, ?_⟩
    filter_upwards [hn, ae_restrict_of_ae_restrict_of_subset
      ((Icc_subset_Ioi_iff lt.le).mpr ha) ig] with s hs hs'
    obtain ⟨it,ih,ij,iu,ie,eq⟩ := hs
    exact ⟨integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ => le_max_right _ _),
      signedComparison (f := f) (g := g) (n := n) (s := s) E hs' it ih ij iu ie eq⟩
  have eq : ∀ᵐ s ∂volume.restrict (Ioi 0), ∀ᵐ w ∂P, f w s = g w s := by
    filter_upwards [zero,ig] with s hz hi
    have dz := (integral_eq_zero_iff_of_nonneg (fun _ => gap_nonneg _ _) hi).mp hz
    exact dz.mono fun _ h => gap_separates h
  have right := ((rightOfPath px).and (rightOfPath py)).mono
    (fun _ h t ht => And.intro (h.1 t ht) (h.2 t ht))
  filter_upwards [denseAgreement right eq] with w hw
  intro t
  simpa [f,g,realPath] using hw t t.2


noncomputable def variationMass (ν ξ : FiniteMeasure ℝ) :=
  ((ν : Measure ℝ).toSignedMeasure - (ξ : Measure ℝ).toSignedMeasure).totalVariation.real univ

theorem gapTriangle (ν ξ η : FiniteMeasure ℝ) :
    gap ν ξ ≤ variationMass ν η + variationMass ξ η := by
  let A := (ν : Measure ℝ).toSignedMeasure
  let B := (ξ : Measure ℝ).toSignedMeasure
  let C := (η : Measure ℝ).toSignedMeasure
  have le : (A-B).totalVariation ≤ (A-C).totalVariation + (B-C).totalVariation := by
    simp only [SignedMeasure.totalVariation_eq_variation]
    nth_rw 1 [← sub_sub_sub_cancel_right A B C]
    exact VectorMeasure.variation_sub_le
  have iw : Integrable weight (A-B).totalVariation := weightTest.integrable _
  have b := integral_mono iw (integrable_const (1:ℝ))
    (fun x => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _)))
  rw [integral_const,smul_eq_mul,mul_one] at b
  refine b.trans ?_
  change (A-B).totalVariation.real univ ≤ (A-C).totalVariation.real univ +
    (B-C).totalVariation.real univ
  rw [← measureReal_add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (le univ)

noncomputable def heatReference (μ : FiniteMeasure ℝ) (t : ℝ) : FiniteMeasure ℝ :=
  if ht : 0 < t then
    ⟨volume.withDensity (fun x => ENNReal.ofReal (HeatStart.evolve μ t x)), by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable μ ht)
          (ae_of_all _ (HeatStart.nonneg μ t))]
      exact ENNReal.ofReal_lt_top⟩
  else μ

omit [IsProbabilityMeasure P] in
theorem initialByVariation
    (ix : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable
      (fun w => variationMass (X t.toNNReal w) (heatReference μ t)) P)
    (iy : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable
      (fun w => variationMass (Y t.toNNReal w) (heatReference μ t)) P)
    (tx : Tendsto (fun t : ℝ => ∫ w, variationMass (X t.toNNReal w)
      (heatReference μ t) ∂P) (𝓝[>] 0) (𝓝 0))
    (ty : Tendsto (fun t : ℝ => ∫ w, variationMass (Y t.toNNReal w)
      (heatReference μ t) ∂P) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (meanGap P (realPath X) (realPath Y)) (𝓝[>] 0) (𝓝 0) := by
  have sum := tx.add ty
  rw [add_zero] at sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sum
    (.of_forall fun _ => integral_nonneg fun _ => gap_nonneg _ _) ?_
  filter_upwards [ix,iy] with t ax ay
  rw [← integral_add ax ay]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => gap_nonneg _ _)
    (ax.add ay) (ae_of_all _ fun _ => gapTriangle _ _ _)


/-- Integrate the restart step over space. The equality identifies the spatial
integral of the actual random defect, without pointwise domination assumptions. -/
theorem spatialDrop {f g a b : ℝ → Ω → ℝ} (t : ℝ≥0) {h ρ : ℝ} (hh : 0 < h)
    (marginals : ∀ᵐ x, Integrable (f x) P ∧ Integrable (g x) P ∧
      Integrable (a x) P ∧ Integrable (b x) P ∧
      (0 ≤ᵐ[P] f x) ∧ (0 ≤ᵐ[P] g x) ∧ (0 ≤ᵐ[P] a x) ∧ (0 ≤ᵐ[P] b x) ∧
      (P[f x | F t] =ᵐ[P] fun w => (h / (402*h)) ^ ρ * a x w) ∧
      (P[g x | F t] =ᵐ[P] fun w => (h / (402*h)) ^ ρ * b x w))
    (coarse : Integrable (fun x => weight x * affinity P (402*h) ρ (a x) (b x)))
    (fine : Integrable (fun x => weight x * affinity P h ρ (f x) (g x))) :
    let D := fun x => ∫ w, defect P F t ρ (f x) (g x) (a x) (b x) w ∂P
    let A := ∫ x, weight x * affinity P (402*h) ρ (a x) (b x)
    let B := ∫ x, weight x * affinity P h ρ (f x) (g x)
    Integrable (fun x => weight x * D x) ∧ 0 ≤ B ∧ B ≤ A ∧
      (∫ x, weight x * D x) / h^ρ = (402:ℝ)^ρ * (A-B) := by
  intro D A B
  let U := fun x => weight x * affinity P (402*h) ρ (a x) (b x)
  let V := fun x => weight x * affinity P h ρ (f x) (g x)
  have hp : 0 < h^ρ := by positivity
  have hc : 0 < (402:ℝ)^ρ := by positivity
  have step : ∀ᵐ x, V x ≤ U x ∧
      weight x * D x = h^ρ * ((402:ℝ)^ρ * (U x - V x)) := by
    filter_upwards [marginals] with x hx
    obtain ⟨hf,hg,ha,hb,pf,pg,pa,pb,ef,eg⟩ := hx
    obtain ⟨_,pd,eq⟩ := zoomDefect hf hg ha hb pf pg pa pb t hh ef eg
    have nn : 0 ≤ D x := integral_nonneg_of_ae pd
    have eq' : D x / h^ρ = (402:ℝ)^ρ *
        (affinity P (402*h) ρ (a x) (b x) - affinity P h ρ (f x) (g x)) := eq
    have le := div_nonneg nn hp.le
    rw [eq'] at le
    refine ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp (nonneg_of_mul_nonneg_right le hc))
      (Real.exp_pos _).le, ?_⟩
    rw [(div_eq_iff hp.ne').mp eq']
    unfold U V
    ring
  have eq : (fun x => weight x * D x) =ᵐ[volume]
      (fun x => h^ρ * ((402:ℝ)^ρ * (U x - V x))) := step.mono fun _ hx => hx.2
  have i : Integrable (fun x => U x - V x) := coarse.sub fine
  refine ⟨((i.const_mul _).const_mul _).congr eq.symm,
    integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.rpow_nonneg hh.le _) (integral_nonneg fun _ => Real.sqrt_nonneg _)),
    integral_mono_ae fine coarse (step.mono fun _ hx => hx.1), ?_⟩
  rw [integral_congr_ae eq, integral_const_mul, integral_const_mul,
      mul_div_cancel_left₀ _ hp.ne']
  exact congrArg (fun z => (402:ℝ)^ρ * z) (integral_sub (f := U) (g := V) coarse fine)

end CriticalGeometry
