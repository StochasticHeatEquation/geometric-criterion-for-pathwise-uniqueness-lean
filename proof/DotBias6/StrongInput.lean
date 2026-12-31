import DotBias6.Marked
import DotBias6.WhiteJoint
import Unified.Local16.StrongRegularInput

/- Actual common input. Both initial measures are read with the same measurable map.
The deterministic-time restart is a path identity under the mass tilt. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Real
open scoped NNReal ENNReal ProbabilityTheory Topology
open SheTheorem Unified Unified.Local16 Unified.Stable Unified.Stable.Laplace
open Unified.Local16.Strong
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (Regular WhiteData MarkedData whiteRecord)
open Group17.StableArray (fullArray futureArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace DotBias6
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance L28_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
universe w
variable {γ : ℝ}

theorem marked_common_change (a : Index) (b : Fixed a.val)
    (hγ : 1/a.val ≤ γ ∧ γ < 1) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ) (f : Reader MarkedData),
      Measurable f ∧ MarkedRestart.{w} a ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM a P F),
        MeasurePreserving (fullArray D .all) P ρ ∧
        ∀ μ ν : State, ν.toMeasure ≤ μ.toMeasure → ∀ d : ℝ, 0 < d →
        (μ.mass : ℝ) - (ν.mass : ℝ) = d → ∀ T : ℝ≥0,
        let X := track (onInput f μ (fullArray D .all))
        let Y := track (onInput f ν (fullArray D .all))
        let u := leftDensity X
        let v := leftDensity Y
        let Z := ratio X Y d
        let Q := Bias.law P Z T
        MarkedPath D b.scheme γ μ X u ∧ MarkedPath D b.scheme γ ν Y v ∧
        (∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure) ∧
        (∀ r : ℝ≥0, ∀ᵐ z ∂Q, ∀ t,
          X (r+t) z = (f (X r z,futureArray D r z)).val t ∧
          Y (r+t) z = (f (Y r z,futureArray D r z)).val t) ∧
        let R := relative b.A b.ξ γ X Y u v
        let L := fun t => driftCorrected a Z R (min t T)
        let K := fun t ω => (amplitudeClock a R 0 (min t T) ω).toReal
        StableMassChange D X Y T Z Q R L K := by
  obtain ⟨ρ,hρ,K,hK,f,hf,hs,hr⟩ := marked_regular_input.{w} a b.regular
    (show RootAux.Admissible a.val γ from ⟨a.property.1,a.property.2.le,hγ.1,hγ.2⟩)
  refine ⟨ρ,hρ,f,hf.measurable,hs,?_⟩
  intro Ω m P hP F hc ht D
  obtain ⟨hp,hr'⟩ := hr D
  refine ⟨hp,?_⟩
  intro μ ν hord d hd he T X Y u v Z Q
  obtain ⟨hx,_,hrx,_,_⟩ := hr' μ
  obtain ⟨hy,_,hry,_,hl⟩ := hr' ν
  have ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure := hl μ hord
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  refine ⟨hx,hy,ho,?_,?_⟩
  · intro r
    filter_upwards [(hrx r).filter_mono hac.ae_le,(hry r).filter_mono hac.ae_le]
      with z h k t using ⟨h t,k t⟩
  · exact marked_mass_change hx hy ho hd he T

#check @marked_common_change
#print axioms marked_common_change

open Theory05.Walsh Theory05.Levy

theorem white_common_change (b : Fixed 2) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ) (f : Reader WhiteData),
      Measurable f ∧ WhiteRestart.{w} ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F),
        MeasurePreserving (whiteRecord W) P ρ ∧
        ∀ μ ν : State, ν.toMeasure ≤ μ.toMeasure → ∀ d : ℝ, 0 < d →
        (μ.mass : ℝ) - (ν.mass : ℝ) = d → ∀ T : ℝ≥0,
        let X := track (onInput f μ (whiteRecord W))
        let Y := track (onInput f ν (whiteRecord W))
        let u := leftDensity X
        let v := leftDensity Y
        let Z := ratio X Y d
        let Q := Bias.law P Z T
        WhitePath W b.scheme γ μ X u ∧ WhitePath W b.scheme γ ν Y v ∧
        (∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure) ∧
        (∀ r : ℝ≥0, ∀ᵐ z ∂Q, ∀ t,
          X (r+t) z = (f (X r z,futureWhite W r z)).val t ∧
          Y (r+t) z = (f (Y r z,futureWhite W r z)).val t) ∧
        IsProbabilityMeasure Q ∧
        (∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
          b ≤ Function.leftLim (massDifference X Y ω) t) ∧
        (∀ s ≤ T, ∀ B : Set Ω, MeasurableSet[F s] B → ∀ r : ℝ, 0 ≤ r →
          Q (B ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
            ENNReal.ofReal r * Q B) ∧
        (∀ s t, s < t → t ≤ T → ∀ B : Set Ω, MeasurableSet[F s] B →
          ∀ g : ℝ → ℝ≥0∞, Measurable g →
            (∫⁻ ω in B, normalized X Y t g ω ∂Q) =
              ∫⁻ ω in B, normalized X Y s (heatBorel ((t:ℝ)-s) g) ω ∂Q) ∧
        let K := whiteDriver b.scheme γ d u v
        Density (Z T) (cap Z T) F P ∧
          ∃ (p : PredictableField F K) (l : LocallySquareIntegrable P K),
            let M := localIntegral W p l
            let q := realEnergy K
            (∀ᵐ ω ∂P, ∀ t, Z t ω = 1 + M t ω) ∧
            (∀ n (B : Fin n → NoiseSet), Theory05.Walsh.Joint W B K M) ∧
            IsStronglyPredictable F q ∧
            (∀ᵐ ω ∂P, Monotone (fun t => q t ω) ∧ Continuous (fun t => q t ω)) ∧
            ∃ ρ, IsLocalizingSequence F ρ P ∧ ∀ n (f : RealTest),
              Martingale (stoppedProcess (f.correct M q) (ρ n)) F P := by
  obtain ⟨ρ,hρ,K,hK,f,hf,hs,hr⟩ := white_regular_input.{w} b.regular
    (show RootAux.Admissible 2 γ from ⟨by norm_num,le_rfl,hγ.1,hγ.2⟩)
  refine ⟨ρ,hρ,f,hf.measurable,hs,?_⟩
  intro Ω m P hP F hc ht W
  obtain ⟨hp,hr'⟩ := hr W
  refine ⟨hp,?_⟩
  intro μ ν hord d hd he T X Y u v Z Q
  obtain ⟨hx,_,hrx,_,_⟩ := hr' μ
  obtain ⟨hy,_,hry,_,hl⟩ := hr' ν
  have ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure := hl μ hord
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  refine ⟨hx,hy,ho,?_,?_⟩
  · intro r
    filter_upwards [(hrx r).filter_mono hac.ae_le,(hry r).filter_mono hac.ae_le]
      with z h k t using ⟨h t,k t⟩
  · obtain ⟨hq,hpos,hpass⟩ := white_mass_bias hx hy ho hd he T
    exact ⟨hq,hpos,hpass,fun _ _ hst ht _ hB _ hfm =>
      white_normalized_heat hx hy ho hd he hst ht hB hfm,white_driver_joint hx hy ho hd he T⟩

#check @white_common_change
#print axioms white_common_change
end DotBias6
