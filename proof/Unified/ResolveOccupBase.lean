import Unified.ResolveDensity
import Unified.ResolveEnvelope
import Unified.ResolveTime

/-! The truncated occupation law is the image of exponentially weighted
time and sample measure under a jointly measurable path version. Its
integral formulas use the original path, with no change at fixed times. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
open Unified.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

namespace Occup

abbrev times (T : ℝ≥0) := volume.restrict (Ioc (0:ℝ) (T:ℝ))
abbrev joint (P : Measure Ω) (T : ℝ≥0) := (times T).prod P
def weight (r : ℝ) (z : ℝ × Ω) := ENNReal.ofReal (Real.exp (-r*z.1))

lemma meas_weight (r : ℝ) : Measurable (weight (Ω:=Ω) r) :=
  (measurable_const.mul measurable_fst).exp.ennreal_ofReal

omit m in
lemma weight_real (r : ℝ) (z : ℝ × Ω) :
    (weight r z).toReal = Real.exp (-r*z.1) := ENNReal.toReal_ofReal (Real.exp_pos _).le

def weighted (P : Measure Ω) (T : ℝ≥0) (r : ℝ) :=
  (joint P T).withDensity (weight r)

instance finite (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0) (r : ℝ) :
    IsFiniteMeasure (weighted P T r) := by
  apply isFiniteMeasure_withDensity
  refine ne_top_of_le_ne_top (b := ∫⁻ _z : ℝ × Ω,
    ENNReal.ofReal (Real.exp (|r| * T)) ∂joint P T) (by rw [lintegral_const]; finiteness)
    (lintegral_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul (neg_le_abs r) hz.2 hz.1.le (abs_nonneg _)))

def version (P : Measure Ω) (X : Paths.Process Ω) : Paths.Process Ω := by
  classical
  exact if h : ∃ Y : Paths.Process Ω, Measurable (Function.uncurry Y) ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω then h.choose else fun _ _ => 0

omit [IsProbabilityMeasure P] in
lemma version_spec (h : RandomPaths P F α ξ X u) :
    Measurable (Function.uncurry (version P X)) ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = version P X t ω := by
  have hv := path_version (fun s => (h.adapted s).mono (F.le _) le_rfl) h.cadlag
  rw [version,dite_eq_left hv]
  exact hv.choose_spec

def read (P : Measure Ω) (X : Paths.Process Ω) (z : ℝ × Ω) := version P X z.1.toNNReal z.2

omit [IsProbabilityMeasure P] in
lemma meas_read (h : RandomPaths P F α ξ X u) : Measurable (read P X) :=
  (version_spec h).1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

lemma regular (h : RandomPaths P F α ξ X u) (hf : Fixed X P) (T : ℝ≥0) :
    ∀ᵐ z ∂joint P T, read P X z ∈ regularMeasures := by
  refine (Measure.ae_prod_iff_ae_ae ((meas_read h) measurable_regularMeasures)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨v,_,hv⟩ := hf s.toNNReal (Real.toNNReal_pos.mpr hs.1)
  filter_upwards [(version_spec h).2,hv] with ω he hw
  change version P X s.toNNReal ω ∈ regularMeasures
  rw [← he]
  exact ⟨v ω,hw⟩

end Occup
open Occup

def occupation (P : Measure Ω) (X : Paths.Process Ω) (T : ℝ≥0) (r : ℝ) : Law :=
  (weighted P T r).map (read P X)

instance occupation_finite (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Paths.Process Ω) (T : ℝ≥0) (r : ℝ) : IsFiniteMeasure (occupation P X T r) :=
  Measure.isFiniteMeasure_map _ _

theorem occupation_regular (h : RandomPaths P F α ξ X u) (hf : Fixed X P)
    (T : ℝ≥0) (r : ℝ) : ∀ᵐ μ ∂occupation P X T r, μ ∈ regularMeasures :=
  (ae_map_iff (meas_read h).aemeasurable measurable_regularMeasures).mpr
    ((withDensity_absolutelyContinuous _ _).ae_le (regular h hf T))

theorem occupation_integral (h : RandomPaths P F α ξ X u) {T : ℝ≥0} {r : ℝ}
    {f : State → ℝ} (hm : Measurable f) (hi : Integrable f (occupation P X T r)) :
    Integrable (fun s : ℝ => Real.exp (-r*s) * (∫ ω, f (X s.toNNReal ω) ∂P)) (times T) ∧
    (∫ μ, f μ ∂occupation P X T r) =
      ∫ s in Ioc (0:ℝ) (T:ℝ), Real.exp (-r*s) * (∫ ω, f (X s.toNNReal ω) ∂P) := by
  let H := fun z : ℝ × Ω => (weight r z).toReal • f (read P X z)
  have hi' := (integrable_map_measure hm.aestronglyMeasurable (meas_read h).aemeasurable).mp hi
  have hH : Integrable H (joint P T) :=
    (integrable_withDensity_iff_integrable_smul₀' (meas_weight r).aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi'
  have he (s : ℝ) : Real.exp (-r*s) * (∫ ω, f (X s.toNNReal ω) ∂P) =
      ∫ ω, H (s,ω) ∂P := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(version_spec h).2] with ω hw
    simp only [H,weight_real,smul_eq_mul,Occup.read,hw]
  simp_rw [he]
  refine ⟨hH.integral_prod_left,?_⟩
  rw [occupation,integral_map (meas_read h).aemeasurable hm.aestronglyMeasurable,
    weighted,integral_withDensity_eq_integral_toReal_smul (meas_weight r)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_prod _ hH

theorem occupation_result (h : RandomPaths P F α ξ X u) (T : ℝ≥0) (r : ℝ) (g : Probe) :
    g.result (occupation P X T r) =
      ∫ s in Ioc (0:ℝ) (T:ℝ), Real.exp (-r*s) * (∫ ω, g.test (X s.toNNReal ω) ∂P) :=
  (occupation_integral h g.measurable (g.integrable _)).2

end Unified.Resolve
