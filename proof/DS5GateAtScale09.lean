import DS5GateEdited09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord cell)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DotCM.Mix (whole)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}
open DotCM DotCM.Mix
open SHEClosed.Actual.Tight (NoiseRecord totalWhite total_meas)
open DS5.Accepted (encode)
open scoped RealInnerProductSpace
variable {ρ₀ : Measure WhiteData} {K₀ : Laws WhiteData} [IsMarkovKernel K₀] {f₀ : Reader WhiteData}

theorem gap_at_scale (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (hx : h = (r:ℝ)) (x : ℝ)
    (reg : Fixed 2) (sol : WhitePath W reg.scheme γ μ X u)
    (hp : 0 < reg.ξ / h^(powerIndex 2 γ))
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f)
    (rep₀ : RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ₀ K₀ f₀)
    (hg : Measurable[clock F s hr 0] g) :
    let V := whiteAfter W s hr x
    ∀ᵐ z ∂P, g z = focus h (powerIndex 2 γ) x (X s z) →
    ∀ t ≤ (1:ℝ≥0), edited W s r x μ f₀ (s+r*t) z =
      X (s+r*t) z + lift h (powerIndex 2 γ) x (inc (lowerPath V f g) (upperPath V f g) t z) := by
  subst h
  exact physical_gap W s hr x reg sol hp rep rep₀ hg

theorem choose_reader (reg : Fixed 2) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) :
    ∃ (ρ₀ : Measure WhiteData) (_ : IsProbabilityMeasure ρ₀)
        (K₀ : Laws WhiteData) (_ : IsMarkovKernel K₀) (f₀ : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ₀ K₀ f₀ := by
  obtain ⟨_,_,_,ρ₀,ip,K₀,mk,f₀,rep,_⟩ := white_shared_kernel.{0} reg.regular (admissible hγ)
  exact ⟨ρ₀,ip,K₀,mk,f₀,rep⟩

theorem translated_path (W : WhiteNoise P F) (s r : ℝ≥0) (x : ℝ)
    (reg : Fixed 2) (sol : WhitePath W reg.scheme γ μ X u)
    (rep₀ : RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ₀ K₀ f₀)
    {θ : Ω → Ω} {Q : Measure Ω} (hq : QuasiMeasurePreserving θ Q P)
    (he : ∀ᵐ z ∂Q, whiteRecord W (θ z) = edit (physical s r x) (whiteRecord W z)) :
    ∀ᵐ z ∂Q, ∀ t, X t (θ z) = edited W s r x μ f₀ t z := by
  filter_upwards [hq.ae (white_original (b:=reg) sol rep₀).2,he] with z hz eq t
  rw [← hz t,eq]
  rfl

#print axioms gap_at_scale
#print axioms choose_reader
#print axioms translated_path
end DS5.Gate09
