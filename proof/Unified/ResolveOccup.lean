import Unified.ResolveOccupDensity

/-! Fubini identities for the nonlinear density terms in the resolvent.
The unweighted bound uses the same occupation estimate at discount zero. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
open Unified.Shift Occup

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}
    {T : ℝ≥0} {q r j : ℝ} {C : ℝ≥0∞}

def densityExpectation (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (g : Probe) (j : ℝ) (p : ℝ × ℝ) :=
  ∫ ω, g.test (X p.1.toNNReal ω) * (u p.1.toNNReal ω p.2 : ℝ)^j ∂P

lemma densityExpectation_nonneg (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (g : Probe) (j : ℝ) (p : ℝ × ℝ) :
    0 ≤ densityExpectation P X u g j p :=
  integral_nonneg fun _ => mul_nonneg (g.positive _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

lemma densityExpectation_measurable (h : RandomPaths P F α ξ X u) (g : Probe) (j : ℝ) :
    Measurable (densityExpectation P X u g j) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono h.predictable (MeasurableSpace.prod_mono
      (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hu : Measurable (fun z : (ℝ × ℝ) × Ω => (u z.1.1.toNNReal z.2 z.1.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hm.comp
      (((measurable_real_toNNReal.comp measurable_fst.fst).prodMk measurable_snd).prodMk
        measurable_fst.snd))
  have hy : Measurable (fun z : (ℝ × ℝ) × Ω => g.test (Occup.read P X (z.1.1,z.2)) *
      (u z.1.1.toNNReal z.2 z.1.2 : ℝ)^j) :=
    (g.measurable.comp ((meas_read h).comp (measurable_fst.fst.prodMk measurable_snd))).mul
      (hu.pow_const j)
  have he : densityExpectation P X u g j = fun p : ℝ × ℝ =>
      ∫ ω, g.test (Occup.read P X (p.1,ω)) * (u p.1.toNNReal ω p.2 : ℝ)^j ∂P := by
    funext p
    apply integral_congr_ae
    filter_upwards [(version_spec h).2] with ω hw
    simp only [Occup.read,hw]
  rw [he]
  exact (hy.stronglyMeasurable.integral_prod_right' (ν:=P)).measurable

theorem occupation_spatial_full (h : RandomPaths P F α ξ X u) (hf : Fixed X P)
    (hr : 0 ≤ r) (hj : 1 ≤ j) (hjq : j ≤ q) (hC : C < ∞)
    (hb : ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C) (g : Probe) :
    ∀ᵐ x : ℝ ∂volume,
      Integrable (fun s => Real.exp (-r*s) * densityExpectation P X u g j (s,x)) (times T) ∧
      (∫ s in Ioc (0:ℝ) (T:ℝ), Real.exp (-r*s) * densityExpectation P X u g j (s,x)) =
        spatial (occupation P X T r) g j x := by
  have he := occupation_envelope h hf hr (hj.trans hjq) hC hb
  filter_upwards [Occup.trace h hf T,he.weighted g (zero_lt_one.trans_le hj) hjq] with x hx hi
  have hm : Measurable (fun μ => g.test μ * value μ x ^ j) :=
    g.measurable.mul ((meas_at x).pow_const j)
  obtain ⟨hi',he'⟩ := occupation_integral h hm hi.1
  have ha : (fun s : ℝ => Real.exp (-r*s) *
      (∫ ω, g.test (X s.toNNReal ω) * value (X s.toNNReal ω) x ^ j ∂P)) =ᵐ[times T]
      (fun s => Real.exp (-r*s) * densityExpectation P X u g j (s,x)) := by
    filter_upwards [hx] with s hs
    apply congrArg (Real.exp (-r*s) * ·)
    apply integral_congr_ae
    filter_upwards [hs] with ω hw
    rw [hw]
  exact ⟨hi'.congr ha, (integral_congr_ae ha).symm.trans he'.symm⟩

theorem occupation_spatial (h : RandomPaths P F α ξ X u) (hf : Fixed X P)
    (hr : 0 ≤ r) (hj : 1 ≤ j) (hjq : j ≤ q) (hC : C < ∞)
    (hb : ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C) (g : Probe) :
    ∀ᵐ x : ℝ ∂volume, (∫ s in Ioc (0:ℝ) (T:ℝ), Real.exp (-r*s) *
      (∫ ω, g.test (X s.toNNReal ω) * (u s.toNNReal ω x : ℝ)^j ∂P)) =
        spatial (occupation P X T r) g j x :=
  (occupation_spatial_full h hf hr hj hjq hC hb g).mono fun _ hw => hw.2

theorem occupation_integrable (h : RandomPaths P F α ξ X u) (hf : Fixed X P)
    (hj : 1 ≤ j) (hjq : j ≤ q) (hC : C < ∞)
    (hb : ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C)
    (g k : Probe) :
    Integrable (fun p => k.f p.2 * densityExpectation P X u g j p) (Clock.spaceTime T) := by
  have he := occupation_envelope h hf (le_refl (0:ℝ)) (hj.trans hjq) hC hb
  have hi := occupation_spatial_full h hf (le_refl (0:ℝ)) hj hjq hC hb g
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul] at hi
  have hm : Measurable (fun p : ℝ × ℝ => k.f p.2 * densityExpectation P X u g j p) :=
    (k.f.continuous.measurable.comp measurable_snd).mul (densityExpectation_measurable h g j)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hi] with x hx
    exact hx.1.const_mul (k.f x)
  apply (he.integrable_rate g k (zero_lt_one.trans_le hj) hjq).congr
  filter_upwards [hi] with x hx
  rw [← hx.2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  exact (Real.norm_of_nonneg (mul_nonneg (k.pos x) (densityExpectation_nonneg ..))).symm

theorem occupation_rate (h : RandomPaths P F α ξ X u) (hf : Fixed X P)
    (hr : 0 ≤ r) (hj : 1 ≤ j) (hjq : j ≤ q) (hC : C < ∞)
    (hb : ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C)
    (g k : Probe) :
    Integrable (fun p : ℝ × ℝ => k.f p.2 * (∫ ω,
      g.test (X p.1.toNNReal ω) * (u p.1.toNNReal ω p.2 : ℝ)^j ∂P)) (Clock.spaceTime T) ∧
    (∫ p : ℝ × ℝ, Real.exp (-r*p.1) * (k.f p.2 * (∫ ω,
      g.test (X p.1.toNNReal ω) * (u p.1.toNNReal ω p.2 : ℝ)^j ∂P)) ∂Clock.spaceTime T) =
      rate (occupation P X T r) g k j := by
  have hi := occupation_integrable h hf hj hjq hC hb g k
  have he : Integrable (fun p : ℝ × ℝ => Real.exp (-r*p.1) *
      (k.f p.2 * densityExpectation P X u g j p)) (Clock.spaceTime T) := by
    refine hi.bdd_mul (c:=1) (by fun_prop) ?_
    rw [Clock.spaceTime]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hp.1.le)
  refine ⟨hi,(integral_prod_symm _ he).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [occupation_spatial_full h hf hr hj hjq hC hb g] with x hx
  rw [← hx.2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  exact mul_left_comm _ _ _

end Unified.Resolve
