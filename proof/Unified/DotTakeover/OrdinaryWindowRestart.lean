import Unified.DotTakeover.OrdinaryWindowPower
import Unified.Local17.PhysicalBridge
import SignedIdentity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowPower
open Unified.Local17 (readQ)
open Unified.Local17.Physical (Law)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem physical_moment_zoom (ν : FM) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (k x : ℝ) :
    Unified.Local17.Physical.moment (Unified.Local17.Physical.focus s k x ν) r =
      s^(-k)*HeatStart.evolve ν (s*r) x := by
  have h := heatZoom ν hs hr k x 0
  simp only [zero_sub,heatKernel_neg,mul_zero,add_zero] at h
  exact h

theorem physical_weight_zoom (ν : FM) {s : ℝ} (hs : 0 < s) (k x : ℝ) :
    Unified.Local17.Physical.wide (Unified.Local17.Physical.focus s k x ν) = weight s k x ν := by
  unfold Unified.Local17.Physical.wide weight obs
  rw [physical_moment_zoom ν hs (by norm_num),physical_moment_zoom ν hs (by norm_num),mul_one,mul_comm s 128]

section law
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a γ k : ℝ} {d : ClockRoot.Driver P F a} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}

theorem weight_integrable {b : SHEClosed.Conditional.Scheme a}
    (sol : SchemePath d b γ μ X u) (v : ℝ≥0) {s : ℝ} (hs : 0 < s) (k x : ℝ) :
    Integrable (fun w => weight s k x (X v w)) P := by
  let y := fun w => s^(-k)*HeatStart.evolve (X v w) (128*s) x
  let z := fun w => obs s k x (X v w)
  have h128 : 0 < 128*s := by positivity
  have mX := (((Strong.path_equation sol).2.1.adapted v).mono (F.le v) le_rfl)
  have my : Measurable y := ((ClosedWindow.heat_fixed_center (128*s) x h128).measurable.comp mX).const_mul _
  have mz : Measurable z := ((ClosedWindow.heat_fixed_center s x hs).measurable.comp mX).const_mul _
  have hy w : 0 ≤ y w := mul_nonneg (Real.rpow_nonneg hs.le _) (HeatStart.nonneg _ _ _)
  have hz w : 0 ≤ z w := mul_nonneg (Real.rpow_nonneg hs.le _) (HeatStart.nonneg _ _ _)
  obtain ⟨iy0,_⟩ := OrdinaryWindow.physical_mean sol v h128 0 x
  have iy1 : Integrable (fun w => HeatStart.evolve (X v w) (128*s) x) P := by simpa using iy0
  have iy : Integrable y P := iy1.const_mul _
  have mw : Measurable (fun w => weight s k x (X v w)) := (my.pow_const _).mul ((mz.const_add 1).pow_const _)
  apply ((integrable_const (1:ℝ)).add iy).mono' mw.aestronglyMeasurable
  filter_upwards [] with w
  rw [Real.norm_of_nonneg (weight_nonneg _ _ _ hs _)]
  have hpow : (y w)^(1/4:ℝ) ≤ 1+y w := by
    by_cases h : y w ≤ 1
    · have hh := Real.rpow_le_rpow (hy w) h (by norm_num : 0 ≤ (1/4:ℝ))
      rw [Real.one_rpow] at hh
      linarith [hy w]
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num : (1/4:ℝ) ≤ 1)
      rw [Real.rpow_one] at hh
      linarith
  have hinv : (1+z w)^(-8:ℝ) ≤ 1 := by
    have hh := Real.rpow_le_rpow_of_nonpos (show 0 < (1:ℝ) by norm_num) (by linarith [hz w] : 1 ≤ 1+z w) (by norm_num : (-8:ℝ) ≤ 0)
    simpa only [Real.one_rpow] using hh
  change (y w)^(1/4:ℝ)*(1+z w)^(-8:ℝ) ≤ 1+y w
  calc _ ≤ (y w)^(1/4:ℝ)*1 := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg (hy w) _)
       _ ≤ _ := by simpa only [mul_one] using hpow

/-- Single-observable conditional law obtained by the original deterministic
restart and scaling: the future normalized state is sampled from Q_(s/t)
starting at the earlier normalized state. No spectral bound is included. -/
def ConditionalZoomRestart (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (K : Law) (k : ℝ) : Prop :=
  ∀ H s t x : ℝ, 0 < s → s ≤ t → t ≤ H →
    P[(fun w => weight s k x (X (H-s).toNNReal w)) | F (H-t).toNNReal] =ᵐ[P]
      fun w => readQ K Unified.Local17.Physical.focus k (s/t) Unified.Local17.Physical.wide
        (Unified.Local17.Physical.focus t k x (X (H-t).toNNReal w))

/-- Derive the integrated physical restart inequality, using exactly Q_b V
and the original restart identity, with integrability obtained from the actual
path (not posited). -/
theorem restart_weight_from_spectral {b : SHEClosed.Conditional.Scheme a}
    (sol : SchemePath d b γ μ X u) {K : Law} {ρ A : ℝ}
    (restart : ConditionalZoomRestart P F X K k)
    (spectral : ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
      readQ K Unified.Local17.Physical.focus k q Unified.Local17.Physical.wide ν ≤ A*q^ρ*Unified.Local17.Physical.wide ν) :
    RestartWeight P X k ρ A := by
  intro H s t x hs hst htH
  have ht := hs.trans_le hst
  let f := fun w => weight s k x (X (H-s).toNNReal w)
  let g := fun w => weight t k x (X (H-t).toNNReal w)
  have if' : Integrable f P := weight_integrable sol _ hs k x
  have ig : Integrable g P := weight_integrable sol _ ht k x
  refine ⟨if',?_⟩
  have hq : s/t ∈ Ioc (0:ℝ) 1 := ⟨by positivity,(div_le_one ht).mpr hst⟩
  have h := integral_mono_ae (integrable_condExp (m:=F (H-t).toNNReal) (μ:=P) (f:=f))
    (ig.const_mul (A*(s/t)^ρ)) (by
      filter_upwards [restart H s t x hs hst htH] with w hw
      rw [hw]; dsimp only [g]
      rw [← physical_weight_zoom _ ht]
      exact spectral (s/t) hq _)
  rw [integral_condExp (F.le _),integral_const_mul] at h
  exact h
end law
end Unified.DotTakeover.OrdinaryWindowPower
#print axioms Unified.DotTakeover.OrdinaryWindowPower.physical_weight_zoom
#print axioms Unified.DotTakeover.OrdinaryWindowPower.weight_integrable
#print axioms Unified.DotTakeover.OrdinaryWindowPower.restart_weight_from_spectral
