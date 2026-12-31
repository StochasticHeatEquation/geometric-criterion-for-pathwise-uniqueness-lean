import Group12.Ratio

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical

namespace SHEUnified.Group12.Ratio
universe v
variable {K : Law} {α γ k b ρ s L : ℝ} {F : State → ℝ}

def testJ (μ : FM) : ℝ := Unified.Local17.probe (Unified.Local17.Physical.moment μ 1)

lemma testJ_m : Measurable testJ := by
  have m := Unified.Local17.Physical.moment_meas zero_lt_one
  exact m.mul m.neg.exp

lemma testJ_nn (μ : FM) : 0 ≤ testJ μ :=
  (Unified.Local17.probe_bounds (show 0 ≤ Unified.Local17.Physical.moment μ 1 from integral_nonneg fun _ => heatKernel_nonneg _ _)).1

lemma testJ_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, testJ μ ≤ C * wide μ := by
  obtain ⟨C,hc,h⟩ := Unified.Local17.Physical.probe_main
  refine ⟨C,hc,fun μ => ?_⟩
  by_cases z : μ = 0
  · rw [z,testJ,Unified.Local17.Physical.moment_zero,Unified.Local17.probe,zero_mul]
    exact mul_nonneg hc (wide_nn _)
  exact (h ⟨μ,z⟩).trans_eq (congrArg (C * ·) (weight_formula ⟨μ,z⟩))

lemma testJ_int (actual : actualLaw.{v} K α γ)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
    Integrable testJ (full K (powerIndex α γ) s μ) := by
  obtain ⟨C,_,h⟩ := testJ_le
  exact ((wide_int actual s hs μ).const_mul C).mono_nonneg testJ_m.aestronglyMeasurable
    (ae_of_all _ testJ_nn) (ae_of_all _ h)

lemma testJ_low (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hl : 0 < L) (ne : (region L).Nonempty) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc b 1, ∀ μ ∈ region L,
      d ≤ act (full K (powerIndex α γ) t) testJ μ := by
  obtain ⟨M,p,hm,hp,hit⟩ := (short_ratios actual hb).2.1 L hl ne
  obtain ⟨h,lo⟩ := Unified.Local17.Physical.probe_box hm
  have low (ν : FM) (hν : ν ∈ region M) : floorJ M ≤ testJ ν := by
    have nz : ν ≠ 0 := by
      intro z
      have hz := hν.1
      rw [z,Unified.Local17.Physical.moment_zero] at hz
      exact (not_le.mpr (inv_pos.mpr hm)) hz
    change Unified.Local17.Physical.floorJ M ≤ Unified.Local17.Physical.J ⟨ν,nz⟩
    exact lo ⟨ν,nz⟩ ⟨hν.2,hν.1⟩
  refine ⟨floorJ M * p,mul_pos h hp,fun t ht μ hμ => ?_⟩
  let Q := full K (powerIndex α γ) t μ
  have tp : t ∈ Ioc (0:ℝ) 1 := ⟨hb.1.trans_le ht.1,ht.2⟩
  letI : IsProbabilityMeasure Q :=
    ⟨full_mass _ _ (((actual_states actual).1 μ).heat _ tp)⟩
  have mass : p ≤ Q.real (region M) := by
    have u := ENNReal.toReal_mono (measure_ne_top Q _) (hit t ht μ hμ)
    rwa [ENNReal.toReal_ofReal hp.le] at u
  have i : Integrable testJ Q := testJ_int actual t tp μ
  have bound := setIntegral_ge_of_const_le_real (region_meas M) (measure_ne_top Q _)
    low i.integrableOn
  exact (mul_le_mul_of_nonneg_left mass h.le).trans (bound.trans
    (setIntegral_le_integral i (ae_of_all _ testJ_nn)))

/-- Outside a large box, relative decay makes the discrete eigenfunction
    arbitrarily small. The short-ratio estimate is used only inside the box. -/
lemma absorb_probe (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (lim : discreteLimit K (powerIndex α γ) b (b^ρ) (1/8) F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc b 1, ∀ μ,
      restoreZero 0 F μ ≤ ε * wide μ +
        D * act (full K (powerIndex α γ) t) testJ μ := by
  let x := Classical.choice inhabited_state
  have aux := lim
  obtain ⟨_,_,_,_,dec,_⟩ := aux
  obtain ⟨L,large,out⟩ := ((eventually_ge_atTop (max (Y x) (Z x)⁻¹)).and (dec ε he)).exists
  have yl := (le_max_left _ _).trans large
  have lp := (yp x).trans_le yl
  have lz : L⁻¹ ≤ Z x := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (zp x))
      ((le_max_right _ _).trans large)
  obtain ⟨d,hd,h⟩ := testJ_low actual hb (L := L) lp ⟨x.val,lz,yl⟩
  let D := L^(1/4:ℝ)/d
  have dp : 0 < D := div_pos (Real.rpow_pos_of_pos lp _) hd
  refine ⟨D,dp,fun t ht μ => ?_⟩
  by_cases mem : μ ∈ region L
  · refine le_add_of_nonneg_of_le (mul_nonneg he.le (wide_nn μ)) ?_
    apply (dom_restored lim μ).trans
    have up : wide μ ≤ L^(1/4:ℝ) := Unified.Theory06.Vague.v_upper mem.2
    exact up.trans ((div_mul_cancel₀ _ hd.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (h _ ht _ mem) dp.le))
  · have nn : 0 ≤ act (full K (powerIndex α γ) t) testJ μ := integral_nonneg testJ_nn
    apply le_add_of_le_of_nonneg _ (mul_nonneg dp.le nn)
    by_cases z : μ = 0
    · rw [z,restoreZero_zero]
      exact mul_nonneg he.le (wide_nn _)
    let y : State := ⟨μ,z⟩
    have oy : y ∉ box Y Z L := fun z => mem ⟨z.2,z.1⟩
    exact (restoreZero_val F y).le.trans <| (out () y oy).trans_eq
      (congrArg (ε * ·) (weight_formula y))

/-- Every fixed nonzero start has the same power, including the atom at zero. -/
theorem probe_return (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (lim : discreteLimit K (powerIndex α γ) b (b^ρ) (1/8) F)
    (pos : positiveBoxes (restoreZero 0 F)) {A : ℝ} (ha : 1 ≤ A)
    (geom : ∀ n : ℕ, ∀ μ, act (full K (powerIndex α γ) (b^n)) wide μ ≤
      A * (b^ρ)^n * wide μ) (x : State) :
    let k := powerIndex α γ
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ s ∈ Ioc (0:ℝ) 1,
      l * s^ρ ≤ readQ K focus k s testJ x.val ∧
      readQ K focus k s testJ x.val ≤ u * s^ρ := by
  let k := powerIndex α γ
  let a := restoreZero 0 F x.val
  let w := wide x.val
  have ap : 0 < a := positive_state pos x
  have wp : 0 < w := (weight_pos yp zn (1/4) 8 x).trans_eq (weight_formula x)
  have Apos := zero_lt_one.trans_le ha
  let ε := (a/2)/(A*w)
  have ep : 0 < ε := by unfold ε; positivity
  have pay : ε * (A*w) = a/2 := div_mul_cancel₀ _ (mul_pos Apos wp).ne'
  obtain ⟨D,dp,cmp⟩ := absorb_probe actual hb lim ep
  obtain ⟨C,hc,glob⟩ := all_scales actual hb hρ ha geom
  obtain ⟨E,he,up⟩ := testJ_le
  have sem := ZoomAccess.scaleFromLaw actual (actual_scaling actual)
  refine ⟨(a/2)/D,E*C*w+1,by positivity,by positivity,fun s hs => ⟨?_,?_⟩⟩
  · obtain ⟨n,t,ht,rfl⟩ := split_ratio hb hs
    have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨hb.1.trans_le ht.1,ht.2⟩
    have np := hpow hb n
    have i := wide_int actual _ np x.val
    have j := full_integrable lim np.1 x.val (((actual_states actual).1 x.val).heat _ np)
    obtain ⟨iy,ey⟩ := compose sem (testJ_int actual) np ht' x.val
    let Q := full K k (b^n) x.val
    let Jt := act (full K k t) testJ
    have bound : (∫ ν, restoreZero 0 F ν ∂Q) ≤ ∫ ν, ε * wide ν + D * Jt ν ∂Q :=
      integral_mono j ((i.const_mul ε).add (iy.const_mul D)) (cmp t ht)
    have de := discrete_powers actual hb lim n x.val
    change (∫ ν, restoreZero 0 F ν ∂Q) = (b^ρ)^n * a at de
    change (∫ ν, Jt ν ∂Q) = act (full K k (b^n*t)) testJ x.val at ey
    rw [integral_add (i.const_mul ε) (iy.const_mul D),integral_const_mul,integral_const_mul,
      de,ey,full_read testJ_m] at bound
    have price : ε * (∫ ν, wide ν ∂Q) ≤ (b^ρ)^n * (a/2) := by
      apply (mul_le_mul_of_nonneg_left (geom n x.val) ep.le).trans
      rw [← pay]
      unfold w
      exact le_of_eq (by ring)
    have tprice : (b^n*t)^ρ ≤ (b^ρ)^n := by
      rw [Real.mul_rpow np.1.le ht'.1.le,
        ← Real.rpow_natCast_mul hb.1.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hb.1.le]
      exact mul_le_of_le_one_right (pow_nonneg (Real.rpow_nonneg hb.1.le _) _)
        (Real.rpow_le_one ht'.1.le ht.2 hρ)
    apply (mul_le_mul_of_nonneg_left tprice (by positivity : 0 ≤ (a/2)/D)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀' dp]
    linarith
  · have a' := glob s hs x.val
    rw [← full_read wide_m] at a'
    rw [← full_read testJ_m]
    have bnd := integral_mono (testJ_int actual s hs x.val)
      ((wide_int actual s hs x.val).const_mul E) up
    rw [integral_const_mul] at bnd
    refine bnd.trans ((mul_le_mul_of_nonneg_left a' he).trans ?_)
    rw [add_mul,one_mul]
    apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg hs.1.le _)
    unfold w
    exact le_of_eq (by ring)

def atom : State := by
  refine ⟨⟨Measure.dirac (0 : ℝ),inferInstance⟩,?_⟩
  intro h
  have e : Measure.dirac (0:ℝ) = 0 := congrArg (fun μ : FM => μ.toMeasure) h
  simpa using congrArg (fun m : Measure ℝ => m univ) e

end SHEUnified.Group12.Ratio
end
#check SHEUnified.Group12.Ratio.probe_return
#print axioms SHEUnified.Group12.Ratio.probe_return
