import SHEUnified.R2.FiniteSource
import SHEUnified.R2.KilledExtension
import Unified.Theory07.Wiener

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Theory07.Killing (Wiener Wiener_brownian Wiener_unique)
open scoped Unified.Conv

/-- The domain is the line for none, and the fixed open interval for some. -/
def openInterval
    (I : ℝ × ℝ) : Unified.Theory10.Window := ⟨Ioo I.1 I.2,isOpen_Ioo⟩

def spatialDomain
    : Option (ℝ × ℝ) → Set ℝ
  | none => univ
  | some I => (openInterval I).V

def stableHeat
    : Option (ℝ × ℝ) → Heat
  | none => freeHeat
  | some I => ((openInterval I).pathDensity Wiener Wiener_brownian).heat

def stableKernel
    : Option (ℝ × ℝ) → ℝ → ℝ → ℝ → ℝ
  | none => fun d y x => heatKernel d (y-x)
  | some I => fun d y x => (openInterval I).density Wiener (d,y) x

def stableTest
    : Option (ℝ × ℝ) → ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ
  | none => heatTest
  | some I => (openInterval I).test Wiener

def stableInput
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω} {T : ℝ≥0}
    (ξ : Ω → FiniteMeasure ℝ) (R : MildSource F P T) :
    Option (ℝ × ℝ) → Ω → ℝ × ℝ → ℝ
  | none => sourceField (startFlow ξ) sourceFlow impulseFlow R
  | some I => sourceField ((openInterval I).initial Wiener ξ)
      ((openInterval I).source Wiener) ((openInterval I).impulse Wiener) R

def stableStart
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω} {T : ℝ≥0}
    (ξ : Ω → FiniteMeasure ℝ) (R : MildSource F P T) (D : Option (ℝ × ℝ))
    (s : ℝ≥0) (φ : ℝ → ℝ) : Ω → ℝ :=
  sourceValue ξ s (stableTest D s φ) R

theorem canonical_wiener
    : IsProbabilityMeasure (Wiener : Measure Traj) ∧
      IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) Wiener ∧
      ∀ W : Measure Traj, IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W → W = Wiener := by
  exact ⟨Unified.Theory07.Killing.Wiener_probability,Wiener_brownian,
    fun W hw => Wiener_unique.unique hw Wiener_brownian⟩

theorem stable_intensity_and_caps
    (a : Index) :
    intensity a = ((volume : Measure ℝ).comap NNReal.toReal).prod ((volume : Measure ℝ).prod
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun z => ENNReal.ofReal
        (a.val * (a.val-1) / Real.Gamma (2-a.val) * z ^ (-1-a.val))))) ∧
    ∀ i : ℕ, IntegrableOn (fun z : ℝ => z) (Ioi ((i:ℝ)+1)) (marks a) ∧
      second a ((i:ℝ)+1) ≠ ∞ := by
  refine ⟨rfl,?_⟩
  intro i
  have h : 0 < (i:ℝ)+1 := by positivity
  exact ⟨large_first a h,second_fin h a⟩

theorem killed_kernel_law
    (I : ℝ × ℝ) (d y : ℝ) (hd : 0 < d) {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ x in B, ‖stableKernel (some I) d y x‖ₑ) =
      Wiener {w : Traj | y + w d.toNNReal ∈ B ∧
        ∀ r ≤ d.toNNReal, y + w r ∈ Ioo I.1 I.2} := by
  let V := openInterval I
  change (∫⁻ x in B, ‖V.density Wiener (d,y) x‖ₑ) = _
  rw [← withDensity_apply _ hB,V.density_law Wiener Wiener_brownian (d,y) hd,
    V.trans_eval Wiener (d,y) hB]
  apply congrArg Wiener
  ext w
  exact and_congr Iff.rfl (V.live_iff (d,y) w)

theorem stable_test_identity
    (D : Option (ℝ × ℝ)) (s : ℝ≥0) (φ : ℝ → ℝ) (y : ℝ) :
    stableTest D s φ (s,y) = (spatialDomain D).indicator φ y := by
  cases D with
  | none => simp [stableTest,spatialDomain,heatTest]
  | some I => simp [stableTest,spatialDomain,Unified.Theory10.Window.test]

theorem stable_test_kernel
    (D : Option (ℝ × ℝ)) {r s : ℝ≥0} (hr : r < s) (φ : ℝ → ℝ) (y : ℝ) :
    stableTest D s φ (r,y) =
      ∫ x, stableKernel D ((s:ℝ) - r) y x * φ x := by
  cases D with
  | none =>
    simp [stableTest,heatTest,hr.ne,backwardTest,stableKernel]
  | some I =>
    exact (openInterval I).test_density Wiener Wiener_brownian (p := (r,y)) hr φ

theorem stable_heat_kernel
    (D : Option (ℝ × ℝ)) (T r : ℝ≥0) (y : ℝ) :
    ⇑((stableHeat D).atom T r y) =ᵐ[volume] fun p =>
      if (r:ℝ) < p.1 ∧ p.1 < (T:ℝ) then stableKernel D (p.1-r) y p.2 else 0 := by
  cases D with
  | none => exact Conv.atom_ae T r y
  | some I =>
    exact (((openInterval I).pathDensity Wiener Wiener_brownian).square T (r,y)).coeFn_toLp

theorem stable_test_bound
    (D : Option (ℝ × ℝ)) (s : ℝ≥0) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    Measurable (stableTest D s φ) ∧ ∀ p, ‖stableTest D s φ p‖ ≤ B := by
  cases D with
  | none => exact ⟨heatTest_meas s hφ,heatTest_bound s hφ hB⟩
  | some I =>
    exact ⟨(openInterval I).test_meas Wiener s hφ,(openInterval I).test_bound Wiener s hB⟩

theorem stable_heat_restricts
    (D : Option (ℝ × ℝ)) : RestrictsHeat (stableHeat D) := by
  cases D with
  | none => exact free_heat_restricts
  | some I => exact window_heat_restricts (openInterval I) Wiener Wiener_brownian

theorem stable_kernel_extension
    (D : Option (ℝ × ℝ)) (d y : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ spatialDomain D → stableKernel D d y x = 0 := by
  cases D with
  | none => simp [spatialDomain]
  | some I => exact killed_density_outside (openInterval I) Wiener Wiener_brownian (d,y)

end SHEUnified.R2

