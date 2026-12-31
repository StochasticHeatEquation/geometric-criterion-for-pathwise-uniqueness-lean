import Unified.Theory07.DensityTest
import Unified.Theory07.Signed
import Unified.Theory07.Powers

/-! Original energy-maximizer-equation.  The actual cert-data kernel is
exp(-ℓ |x-y|), with ℓ=119/100 and no normalization factor.  The theorem
below retains every L¹ probability density in L², not only those with
finite second moment.  Based on the checked historical ExactReuse20 proof. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Convolution
namespace Unified.DotTakeover.EnergyMaximizer
open Unified.Theory07

def ProbabilityDensity (h : ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ h x) ∧ (∫ x, h x) = 1 ∧ MemLp h 2 volume

theorem probability_density_iff {h : ℝ → ℝ} :
    ProbabilityDensity h ↔ Density h := by
  constructor
  · rintro ⟨hn,hm,h₂⟩
    have hi : Integrable h := by
      by_contra hh
      rw [integral_undef hh] at hm
      exact zero_ne_one hm
    exact ⟨hn,hi,hm,by simpa only [pow_two] using
      (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp h₂⟩
  · intro h
    refine ⟨h.nonneg,h.mass,(memLp_two_iff_integrable_sq h.integrable.aestronglyMeasurable).mpr ?_⟩
    simpa only [pow_two] using h.square

def literalKernel (ℓ x y : ℝ) := Real.exp (-ℓ * |x-y|)
def literalPotential (ℓ : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  ∫ y, literalKernel ℓ x y * h y
def literalEnergy (ℓ s : ℝ) (h : ℝ → ℝ) :=
  (∫ x, h x * literalPotential ℓ h x) - s * (∫ x, (h x)^2)
def energyRange (ℓ s : ℝ) := literalEnergy ℓ s '' {h : ℝ → ℝ | ProbabilityDensity h}

theorem kernel_match (ℓ x y : ℝ) : literalKernel ℓ x y = kernel ℓ x y := rfl
theorem potential_match (ℓ : ℝ) (h : ℝ → ℝ) : literalPotential ℓ h = potential ℓ h := rfl
theorem literal_convolution (ℓ : ℝ) (h : ℝ → ℝ) :
    literalPotential ℓ h = expKernel ℓ ⋆ h := potential_eq_convolution ℓ h

theorem energy_match (ℓ s : ℝ) (h : ℝ → ℝ) :
    literalEnergy ℓ s h = energy ℓ s h := by
  simp only [literalEnergy,energy,potential_match,pow_two]
theorem energy_coordinates_match (ℓ s : ℝ) (h : ℝ → ℝ) :
    literalEnergy ℓ s h = interaction ℓ h h - s * diag h := rfl

theorem energy_le_one {ℓ s : ℝ} (hl : 0 < ℓ) (hs : 0 < s)
    {h : ℝ → ℝ} (hh : ProbabilityDensity h) : literalEnergy ℓ s h ≤ 1 := by
  have hd := probability_density_iff.mp hh
  have hi : Integrable (fun x => h x * potential ℓ h x) :=
    hd.integrable.mul_bdd (potential_meas ℓ hd) (ae_of_all _ (potential_norm hl hd))
  have hp : (∫ x, h x * potential ℓ h x) ≤ 1 := by
    refine (integral_mono_ae hi hd.integrable ?_).trans hd.mass.le
    filter_upwards [hd.nonneg] with x hx
    exact mul_le_of_le_one_right hx (potential_bounds hl hd x).2
  rw [energy_match]
  unfold energy
  exact (sub_le_self _ (mul_nonneg hs.le (integral_nonneg fun x => mul_self_nonneg _))).trans hp

theorem energyRange_bddAbove {ℓ s : ℝ} (hl : 0 < ℓ) (hs : 0 < s) : BddAbove (energyRange ℓ s) := by
  refine ⟨1,?_⟩
  rintro v ⟨h,hh,rfl⟩
  exact energy_le_one hl hs hh

/-- Attainment at exactly the named supremum, original kernel version. -/
theorem energy_maximizer_equation {ℓ s m₀ : ℝ} {h : ℝ → ℝ}
    (hl : 0 < ℓ) (hs : 0 < s) (hh : ProbabilityDensity h)
    (he : literalEnergy ℓ s h = m₀)
    (hmax : IsLUB (energyRange ℓ s) m₀) :
    ∀ᵐ x ∂(volume : Measure ℝ), h x = max (literalPotential ℓ h x - m₀) 0 / s := by
  rw [potential_match]
  apply maximizer_equation hl hs hh.1 hh.2.1 hh.2.2
  · rwa [← energy_match]
  · intro g hg hm hg₂
    rw [← energy_match]
    exact hmax.1 ⟨g,⟨hg,hm,hg₂⟩,rfl⟩

theorem energy_maximizer_at_sSup {ℓ s : ℝ} {h : ℝ → ℝ}
    (hl : 0 < ℓ) (hs : 0 < s) (hh : ProbabilityDensity h)
    (attained : literalEnergy ℓ s h = sSup (energyRange ℓ s)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      h x = max (literalPotential ℓ h x - sSup (energyRange ℓ s)) 0 / s := by
  have hne : (energyRange ℓ s).Nonempty := ⟨_,⟨h,hh,rfl⟩⟩
  exact energy_maximizer_equation hl hs hh attained (isLUB_csSup hne (energyRange_bddAbove hl hs))

/-- The fixed rate prescribed by cert-data and the actual convolution. -/
abbrev certificateRate : ℝ := 119/100
theorem certificate_kernel (x y : ℝ) :
    kernel certificateRate x y = Real.exp (-(119/100:ℝ) * |x-y|) := rfl

theorem certificate_energy_maximizer {s m₀ : ℝ} {h : ℝ → ℝ}
    (hs : 0 < s) (hn : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ h x)
    (hm : (∫ x, h x) = 1) (h₂ : MemLp h 2 volume)
    (he : literalEnergy certificateRate s h = m₀)
    (hmax : IsLUB (energyRange certificateRate s) m₀) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      h x = max ((expKernel (119/100:ℝ) ⋆ h) x - m₀) 0 / s := by
  rw [← literal_convolution]
  exact energy_maximizer_equation (by norm_num) hs ⟨hn,hm,h₂⟩ he hmax

theorem certificate_energy_maximizer_sSup {s : ℝ} {h : ℝ → ℝ}
    (hs : 0 < s) (hn : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ h x)
    (hm : (∫ x, h x) = 1) (h₂ : MemLp h 2 volume)
    (attained : (interaction certificateRate h h) - s * diag h =
      sSup (energyRange certificateRate s)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      h x = max ((expKernel (119/100:ℝ) ⋆ h) x - sSup (energyRange certificateRate s)) 0 / s := by
  rw [← literal_convolution]
  exact energy_maximizer_at_sSup (by norm_num) hs ⟨hn,hm,h₂⟩
    (by rwa [energy_coordinates_match])

#print axioms energy_maximizer_equation
#print axioms energy_maximizer_at_sSup
#print axioms certificate_energy_maximizer
#print axioms certificate_energy_maximizer_sSup
end Unified.DotTakeover.EnergyMaximizer
