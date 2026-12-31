import DS5GateSourceMass09
import DS5GateSubtract09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16 Unified.Local16.Strong
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
open DotCM DotCM.Canon DotCM.Mix
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv Topology RealInnerProductSpace
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ ξ : ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild

/-- The two original decoded paths with identical physical initial value
    satisfy the normalized signed weak equation, on the given noise. -/
theorem actual_weak (W : WhiteNoise P G) (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f)
    (hg : Measurable[G 0] g) :
    let X := lowerPath W f g
    let Y := upperPath W f g
    let u := leftDensity X
    let v := leftDensity Y
    let a := gap (whole hp) γ u v
    Shift.RandomPaths P G 2 g X u ∧ Shift.RandomPaths P G 2 g Y v ∧
    ∃ (p : Tail.Pred G a) (hf : ∀ᵐ z ∂P, Tail.clock 2 0 1 a z ≠ ∞),
      WeakWhiteSigned (white_window W p hf) Y X (actualS G ξ γ v) := by
  intro X Y u v a
  have low := ordinary_on_input W hp hγ rep hg
  have hb : 0 < volume.real rect.carrier := by rw [DS5.Gauss.rect_mass]; norm_num
  have high := gaussian_translated_source_family W hp hγ rep hg rect hb
  have h₁ : Shift.RandomPaths P G 2 g X u := low.data
  have h₂ : Shift.RandomPaths P G 2 g Y v := high.2.1
  have p : Tail.Pred G a := gap_pred (whole hp) γ h₁.predictable h₂.predictable
  have hn : 0 ≤ γ := (admissible hγ).pos.le
  have he := readers_energy W hp hγ rep hg
  have hm : ∀ᵐ z ∂P, MemLp (Couple.Lip.slice (diff u v) z) 2 (Clock.spaceTime 1) := by
    filter_upwards [he] with z hz
    simpa only [Nat.cast_one] using hz 1
  have hf := gap_clock (whole hp) hn hγ.2.le h₁.predictable h₂.predictable hm
  have hl := gap_local (whole hp) hn hγ.2.le h₁.predictable h₂.predictable he
  have hs : ScalarData P G 1 none (forcing ξ γ v) := actual_scalar W hp hγ.1 hγ.2 rep hg
  refine ⟨h₁,h₂,p,hf,?_⟩
  intro φ hφ
  obtain ⟨pu,lu,hu⟩ := low.equation φ hφ
  obtain ⟨pv,lv,hv⟩ := high.2.2 φ hφ
  have hdiff := noise_subtract W hp hγ (X:=X) (Y:=Y) hφ pu lu pv lv p hl hf
  filter_upwards [hu,hv,hdiff,actual_source hs] with z hz hz' hd hsrc t ht
  obtain ⟨_,_,il,el⟩ := hz.2 t
  obtain ⟨_,_,_,iu,ih,eu⟩ := hz' t
  have hf' := block_forcing hp hn hγ.2.le (X:=Y) hs z hφ ht ih
  have se : sourceTest (actualS G ξ γ v) (block 0 t φ) z =
      Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ),
        ∫ y : ℝ, DotCM.tested ξ γ Y φ s.toNNReal z y * unitCell rect (s,y)) := by
    rw [sourceTest,actualS,hsrc]
    exact hf'
  change pair (Y t z) φ = pair (g z) φ +
      (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), drift Y φ z s) +
      Real.sqrt 2 * localIntegral W pv lv t z + Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ),
        ∫ y : ℝ, DotCM.tested ξ γ Y φ s.toNNReal z y * unitCell rect (s,y)) at eu
  change pair (X t z) φ = pair (g z) φ +
      (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), drift X φ z s) +
      Real.sqrt 2 * localIntegral W pu lu t z at el
  change IntegrableOn (Gaussian.drift X φ z) (Ioc 0 (t:ℝ)) volume at il
  change IntegrableOn (Gaussian.drift Y φ z) (Ioc 0 (t:ℝ)) volume at iu
  rw [eu,el,hd t ht,se,integral_sub iu il]
  exact (show ∀ b c e f h j : ℝ,
      b + 1/2*c + e + f - (b + 1/2*h + j) =
        1/2*(c-h) + (e-j) + f from by intros; ring) _ _ _ _ _ _

#print axioms actual_weak
end DS5.Gate09
