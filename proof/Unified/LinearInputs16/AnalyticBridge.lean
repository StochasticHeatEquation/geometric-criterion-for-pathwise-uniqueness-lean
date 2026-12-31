import Unified.LinearInputs16.DirichletFinal
import Unified.LinearInputs16.ProjectEntry
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16
open Unified.Theory10 Unified.Conv SHEUnified.R2
open scoped Unified.Conv

theorem canonical_density_analytic {a b : ℝ} (hab : a < b) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    (interval a b).density canonicalWiener (d,y) =ᵐ[volume] analyticDirichletKernel a b d.toNNReal y := by
  have he := (interval a b).density_law canonicalWiener canonicalWiener_brownian (d,y) hd
  have hw := analyticDirichlet_row hab (Real.toNNReal_pos.mpr hd) y
  rw [Real.coe_toNNReal d hd.le] at hw
  rw [← hw] at he
  have h1 : Measurable (fun z => ‖(interval a b).density canonicalWiener (d,y) z‖ₑ) :=
    ((interval a b).density_row canonicalWiener (d,y)).eNorm
  have h2 : Measurable (fun z => ENNReal.ofReal (analyticDirichletKernel a b d.toNNReal y z)) :=
    (analyticDirichlet_meas hab (Real.toNNReal_pos.mpr hd) y).ennreal_ofReal
  have hE := (withDensity_eq_iff_of_sigmaFinite (μ:=volume) h1.aemeasurable h2.aemeasurable).mp he
  filter_upwards [hE] with z hz
  have hn := (interval a b).density_nonneg canonicalWiener (d,y) z
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg hn] at hz
  exact (ENNReal.ofReal_eq_ofReal_iff hn (analyticDirichlet_nonneg hab (Real.toNNReal_pos.mpr hd) y z)).mp hz

def analyticKernel (D : Option (ℝ × ℝ)) (d y x : ℝ) : ℝ :=
  match D with
  | none => heatKernel d (y-x)
  | some I => if 0 < d then analyticDirichletKernel I.1 I.2 d.toNNReal y x else 0

def ValidDomain (D : Option (ℝ × ℝ)) : Prop := ∀ I, D = some I → I.1 < I.2

theorem stableKernel_eq_analytic (D : Option (ℝ × ℝ)) (hD : ValidDomain D)
    {d : ℝ} (hd : 0 < d) (y : ℝ) :
    stableKernel D d y =ᵐ[volume] analyticKernel D d y := by
  cases D with
  | none => exact ae_of_all _ fun _ => rfl
  | some I =>
    have hab := hD I rfl
    filter_upwards [canonical_density_analytic hab hd y] with x hx
    change (openInterval I).density canonicalWiener (d,y) x = if 0 < d then analyticDirichletKernel I.1 I.2 d.toNNReal y x else 0
    rw [if_pos hd]
    exact hx

theorem analyticKernel_symm (D : Option (ℝ × ℝ)) (d y x : ℝ) :
    analyticKernel D d y x = analyticKernel D d x y := by
  cases D with
  | none =>
    change heatKernel d (y-x) = heatKernel d (x-y)
    rw [show y-x = -(x-y) by ring,heatKernel_neg]
  | some I =>
    simp only [analyticKernel]
    split_ifs
    · exact analyticDirichlet_symm _ _ _ _ _
    · rfl

theorem canonical_test_analytic (D : Option (ℝ × ℝ)) (hD : ValidDomain D) {t s : ℝ≥0}
    (hs : s < t) (φ : ℝ → ℝ) (y : ℝ) :
    stableTest D t φ (s,y) = ∫ x, analyticKernel D ((t:ℝ)-s) y x * φ x := by
  rw [stable_test_kernel D hs φ y]
  apply integral_congr_ae
  filter_upwards [stableKernel_eq_analytic D hD (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)) y] with x hx
  rw [hx]

theorem canonical_test_zero (D : Option (ℝ × ℝ)) (t : ℝ≥0) (φ : ℝ → ℝ) (y : ℝ) :
    stableTest D t φ (t,y) = (spatialDomain D).indicator φ y := stable_test_identity D t φ y

theorem dirichletMode_boundary {a b : ℝ} (hab : a < b) (n : ℕ) :
    dirichletMode a b n a = 0 ∧ dirichletMode a b n b = 0 := by
  constructor
  · simp [dirichletMode]
  · exact dirichlet_freq_boundary hab n

def dirichletModeD (a b : ℝ) (n : ℕ) (y : ℝ) := dirichletFreq a b n * Real.cos (dirichletFreq a b n * (y-a))

theorem dirichletMode_deriv (a b : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (dirichletMode a b n) (dirichletModeD a b n y) y := by
  have h := (((hasDerivAt_id y).sub_const a).const_mul (dirichletFreq a b n)).sin
  convert h using 1
  · rfl
  · simp [dirichletModeD,mul_comm]

theorem dirichletMode_generator (a b : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (dirichletModeD a b n) (-(dirichletFreq a b n)^2 * dirichletMode a b n y) y := by
  have h := (((hasDerivAt_id y).sub_const a).const_mul (dirichletFreq a b n)).cos.const_mul (dirichletFreq a b n)
  convert h using 1
  · rfl
  · simp only [dirichletMode,id_eq,mul_one]
    ring

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.canonical_density_analytic
#print axioms Unified.LinearInputs16.canonical_test_analytic
#print axioms Unified.LinearInputs16.analyticKernel_symm
#print axioms Unified.LinearInputs16.dirichletMode_generator
