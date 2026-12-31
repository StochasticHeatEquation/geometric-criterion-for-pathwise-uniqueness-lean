import R11GateSourceEq

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16.Strong (Fixed)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Unified.Conv
namespace DS5.L08Gate
set_option maxHeartbeats 2500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ : ℝ} {u v : Paths.Field Ω}

def rawDrive (a : Fixed 2) (γ : ℝ) (u v : Paths.Field Ω) (s : ℝ≥0) (z : Ω) (y : ℝ) :
    Conv.Space :=
  if 0 < s then diff (amplitude a.scheme γ u) (amplitude a.scheme γ v) s z y •
    (stableHeat none).atom 1 s y else 0

def rawHeat (ξ γ : ℝ) (v : Paths.Field Ω) (z : Ω) : Conv.Space :=
  ∫ q, (stableHeat none).atom 1 q.1 q.2 ∂DS5.Mass.white ξ γ v z

def RawWhite (W : WhiteNoise P G) (a : Fixed 2) (γ : ℝ) (u v : Paths.Field Ω) : Prop :=
  ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
    slice (diff u v) z p = rawHeat a.ξ γ v z p +
      Tail.walshMap Conv.basis W 1 (rawDrive a γ u v) 1 z p

theorem raw_drive (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1) (u v : Paths.Field Ω) :
    drive (stableHeat none) 1 (coeff a γ u v) (diff u v) = rawDrive a γ u v := by
  funext s z y
  simp only [drive,rawDrive,coeff_mul a hγ hl]

theorem raw_of_walsh (W : WhiteNoise P G) (a : Fixed 2)
    {p : Tail.Pred G (rawDrive a γ u v)}
    {hf : ∀ᵐ z ∂P, Tail.clock 2 0 1 (rawDrive a γ u v) z ≠ ∞}
    {M : ℝ≥0 → Ω → Conv.Space} (hw : Tail.Walsh W Conv.basis p hf M)
    (he : ∀ᵐ z ∂P, ∀ᵐ x ∂Clock.spaceTime 1,
      slice (diff u v) z x = rawHeat a.ξ γ v z x + M 1 z x) :
    RawWhite W a γ u v := by
  filter_upwards [hw.unique (Tail.walshMap_spec Conv.basis W p hf),he] with z hz eq
  rw [← hz 1]
  exact eq

theorem raw_mild (W : WhiteNoise P G) (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v)
    (hs : ScalarData P G 1 none (forcing a.ξ γ v))
    (he : RawWhite W a γ u v) : LinearMild W a γ u v := by
  have hw : Group16Stop.white W (stableHeat none) 1 (coeff a γ u v) (diff u v) =
      Tail.walshMap Conv.basis W 1 (rawDrive a γ u v) 1 := by
    rw [Group16Stop.white,raw_drive a hγ hl]
  have h₀ : Group16Stop.initial (stableHeat none) 1 (spatialDomain none) 0 = 0 := by
    simp [Group16Stop.initial]
  have ht := time_le 1
  unfold LinearMild Group16Stop.Mild
  rw [hw]
  refine ⟨⟨Measurable.sub hv.coe_nnreal_real hu.coe_nnreal_real,?_⟩,?_⟩
  · filter_upwards [he] with z hz
    apply (memLp_congr_ae hz).mpr
    exact (((Lp.memLp (rawHeat a.ξ γ v z)).mono_measure ht).add
      ((Lp.memLp (Tail.walshMap Conv.basis W 1 (rawDrive a γ u v) 1 z)).mono_measure ht))
  filter_upwards [actual_source hs,he] with z hs' hz
  have ho : Group16Stop.source (stableHeat none) 1 (spatialDomain none)
        (asSource 1 (forcing a.ξ γ v) (zeroAtoms G) z) = rawHeat a.ξ γ v z := by
    rw [Group16Stop.source,hs',show spatialDomain none = univ by rfl,univ_prod_univ,setIntegral_univ]
    rfl
  filter_upwards [hz.filter_mono (ae_mono (strip_le 1 (spatialDomain none)))] with p hp
  rw [h₀,ho,hp]
  simp [Group16Stop.value,Group16Stop.drift,slice]

#print axioms raw_drive
#print axioms raw_of_walsh
#print axioms raw_mild
end DS5.L08Gate
