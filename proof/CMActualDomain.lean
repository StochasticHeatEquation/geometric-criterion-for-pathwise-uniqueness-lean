import CMWhiteReady
import CMStableReady
import CMHeatEvent

/-! The original smallness threshold and physical active rectangle. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open SHEUnified.Group11.Source (Z)
open Unified.Gaussian

omit [IsProbabilityMeasure P] in
theorem equation_energy {X : Paths.Process Ω} {u : Paths.Field Ω} {S : Kernel Ω Z} {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    (d : DifferenceEq P F 2 γ T S X u H J M) :
    ∀ᵐ ω ∂P, pathEnergy H T ω ≠ ∞ := by
  filter_upwards [d.clock] with ω hw
  simpa only [Tail.clock,pathEnergy,spatialEnergy,NNReal.coe_zero,
    ENNReal.rpow_ofNat,eNorm_pow] using hw

theorem physical_small {h : ℝ≥0} {ξ ξ₀ : ℝ} (hh : 0 < h) (h0 : 0 < ξ₀)
    (he : ξ ≤ (h:ℝ)^k * ξ₀) : 0 < (h:ℝ)^k * ξ₀ ∧ (h:ℝ)^(-k) * ξ ≤ ξ₀ := by
  have hp : 0 < (h:ℝ) := NNReal.coe_pos.mpr hh
  rw [Real.rpow_neg hp.le,inv_mul_le_iff₀ (by positivity : 0 < (h:ℝ)^k)]
  exact ⟨by positivity,he⟩

theorem zoom_active_set {h : ℝ≥0} (hh : 0 < h) (hu : h ≤ 1)
    (hx : |x| ≤ 1) (k : ℝ) {b : Fixed α} (hA : Icc (-2:ℝ) 2 ⊆ b.A) :
    Icc (-(1/4):ℝ) (1/4) ⊆ (zoomFixed b hh k x).A := by
  have hs : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr (by exact_mod_cast hu)
  have hn := Real.sqrt_nonneg (h:ℝ)
  intro y hy
  apply hA
  change x+Real.sqrt h*y ∈ Icc (-2:ℝ) 2
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := hy
  constructor <;> nlinarith

end DotCM.Mix
#check @DotCM.Mix.equation_energy
#print axioms DotCM.Mix.equation_energy
#check @DotCM.Mix.physical_small
#print axioms DotCM.Mix.physical_small
#check @DotCM.Mix.zoom_active_set
#print axioms DotCM.Mix.zoom_active_set
