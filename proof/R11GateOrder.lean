import DS5MassLaw
import DS5PhysicalArea
import DS5White
import DS5Sections
import L13GaussianFull17
import Unified.Local16.StrongCoefficient

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open DS5.Box DS5.Physical
open Unified.Local16.Strong (Fixed amplitude_lip)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace DS5.L08Gate
set_option maxHeartbeats 2000000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} {γ ξ : ℝ} {u v : Paths.Field Ω}

def diff (u v : Paths.Field Ω) : ScalarField Ω :=
  fun t z y => (v t z y : ℝ) - (u t z y : ℝ)

def coeff (a : Fixed 2) (γ : ℝ) (u v : Paths.Field Ω) : ScalarField Ω :=
  fun t z y => diff (amplitude a.scheme γ u) (amplitude a.scheme γ v) t z y / diff u v t z y

theorem coeff_mul (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1) (t : ℝ≥0) (z : Ω) (y : ℝ) :
    coeff a γ u v t z y * diff u v t z y =
      diff (amplitude a.scheme γ u) (amplitude a.scheme γ v) t z y := by
  have hb := amplitude_lip (u:=v) (v:=u) a hγ hl t z y
  change |diff (amplitude a.scheme γ u) (amplitude a.scheme γ v) t z y| ≤
    a.lip γ * |diff u v t z y| at hb
  unfold coeff
  by_cases h : diff u v t z y = 0
  · rw [h,abs_zero,mul_zero,abs_nonpos_iff] at hb
    rw [h,mul_zero,hb]
  exact div_mul_cancel₀ _ h

theorem coeff_bound (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (t : ℝ≥0) (z : Ω) (y : ℝ) :
    ‖coeff a γ u v t z y‖ ≤ a.lip γ := by
  rw [Real.norm_eq_abs,coeff,abs_div]
  by_cases h : diff u v t z y = 0
  · rw [h,abs_zero,div_zero]
    exact mul_nonneg hγ (Real.rpow_nonneg a.pos.le _)
  exact (div_le_iff₀ (abs_pos.mpr h)).mpr (amplitude_lip (u:=v) (v:=u) a hγ hl t z y)

theorem coeff_multiplier (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v) :
    Multiplier G (spatialDomain none) (coeff a γ u v) (a.lip γ) := by
  refine ⟨?_,mul_nonneg hγ (Real.rpow_nonneg a.pos.le _),coeff_bound a hγ hl,?_⟩
  · exact Measurable.div
      (Measurable.sub (amplitude_pred a.scheme γ hv).coe_nnreal_real
        (amplitude_pred a.scheme γ hu).coe_nnreal_real)
      (Measurable.sub hv.coe_nnreal_real hu.coe_nnreal_real)
  intro _ _ y hy
  exact False.elim (hy (mem_univ y))

def zeroAtoms (G : Filtration ℝ≥0 m) : Inserts G 0 where
  time i := Fin.elim0 i
  mass i := Fin.elim0 i
  stop i := Fin.elim0 i
  known i := Fin.elim0 i

def forcing (ξ γ : ℝ) (v : Paths.Field Ω) (z : Ω) (p : ℝ × ℝ) :=
  DS5.Gauss.rect.carrier.indicator
    (fun p => max (DS5.Mass.density ξ γ v (z,p.1.toNNReal,p.2)) 0) p

def Linear [G.IsComplete P] [G.IsRightContinuous] (W : WhiteNoise P G) (a : Fixed 2) (γ : ℝ) (u v : Paths.Field Ω) : Prop :=
  ScalarData P G 1 none (forcing a.ξ γ v) ∧
  Group16Stop.Mild P G 1 (spatialDomain none) (stableHeat none)
    (fun _ => 0) (asSource 1 (forcing a.ξ γ v) (zeroAtoms G)) 0 (diff u v)
      (Group16Stop.white W (stableHeat none) 1 (coeff a γ u v) (diff u v))

theorem compare_area [G.IsComplete P] [G.IsRightContinuous]
    (W : WhiteNoise P G) (a : Fixed 2)
    (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v)
    (lin : Linear W a γ u v) :
    ∀ᵐ z ∂P, ∀ᵐ p ∂area, fld u (z,p) ≤ fld v (z,p) := by
  have mul := coeff_multiplier a hγ hl hu hv
  have force : ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime 1, 0 ≤ forcing a.ξ γ v z p :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => indicator_nonneg (fun _ _ => le_max_right _ _) _
  have ha : ValidDomain none := by intro I eq; cases eq
  have ht : ∀ᵐ z ∂P, proper 1 none (zeroAtoms G) z :=
    ae_of_all _ fun _ i => Fin.elim0 i
  have hμ : ∀ᵐ _z ∂P, ∀ᵐ y ∂(0 : FiniteMeasure ℝ).toMeasure, y ∈ spatialDomain none :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => mem_univ _
  have nonneg := (gaussian_linear_positive W ha mul lin.1 force
    (μ:=fun _ => 0) measurable_const hμ ht lin.2).1
  have emb : QuasiMeasurePreserving embed area (Clock.spaceTime 1) :=
    ⟨embed_meas.aemeasurable,Measure.absolutelyContinuous_of_le embed_le⟩
  filter_upwards [nonneg] with z hz
  filter_upwards [emb.ae hz] with p hp
  change 0 ≤ (spatialDomain none).indicator (diff u v ((p.1:ℝ).toNNReal) z) p.2 at hp
  rw [Real.toNNReal_coe,indicator_of_mem (show p.2 ∈ spatialDomain none from mem_univ _)] at hp
  exact sub_nonneg.mp hp

#print axioms coeff_mul
#print axioms coeff_bound
#print axioms coeff_multiplier
#print axioms compare_area
end DS5.L08Gate
