import CMImageRestart
import CMImageProbability

/-! Join the same-array statement to the actual transformed tested
equation in time measured from the initial cut. This is the white-noise
input for local-noise-change-proof, before solving the comparison and
moment estimates. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {ξ γ : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}

set_option maxHeartbeats 2200000 in
theorem gaussian_source_at_cut (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    {s : ℝ≥0} (hs : ∀ p ∈ B.carrier, (s:ℝ) < p.1) :
    let G := Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s)
    let V := newWhite W s
    let g := initialAt W r μ s
    let C := atCut B hs
    let X := fun t ω => solution r (g ω) (Couple.whiteCode V ω) t
    let U := translated V g (solution r) C
    Measurable[G 0] g ∧ OrdinarySolution V ξ γ g X ∧
    (∀ᵐ ω ∂P, atState r μ s (edit B (whiteRecord W ω)) = g ω ∧
      ∀ u, atState r μ (s+u) (whiteRecord W ω) = X u ω ∧
        atState r μ (s+u) (edit B (whiteRecord W ω)) = U u ω) ∧
    ‖unitCell C‖ = 1 ∧
    Shift.RandomPaths P G 2 g U (leftDensity U) ∧
    ∀ f, Gaussian.IsTest f →
      ∃ (p : PredictableField G (tested ξ γ U f))
        (l : LocallySquareIntegrable P (tested ξ γ U f)),
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          Integrable f (g ω : Measure ℝ) ∧ Integrable f (U t ω : Measure ℝ) ∧
          Integrable (deriv (deriv f)) (U t ω : Measure ℝ) ∧
          IntegrableOn (Gaussian.drift U f ω) (Ioc 0 (t:ℝ)) volume ∧
          IntegrableOn (fun z : Plane =>
            tested ξ γ U f z.1.toNNReal ω z.2 * unitCell C z)
            (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)) volume ∧
          Gaussian.pair (U t ω) f = Gaussian.pair (g ω) f +
            (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift U f ω s) +
            Real.sqrt 2 * localIntegral V p l t ω +
            Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ),
              ∫ y : ℝ, tested ξ γ U f s.toNNReal ω y * unitCell C (s,y)) := by
  have hg := start_meas W hξ hγ hr μ s
  have hc : 0 < volume.real (atCut B hs).carrier := by rw [cut_vol]; exact hB
  exact ⟨hg,ordinary_on_input (newWhite W s) hξ hγ hr hg,
    from_same_start W hξ hγ hr μ B hB hs,
    gaussian_translated_source_family (newWhite W s) hξ hγ hr hg (atCut B hs) hc⟩

theorem gaussian_post_cut (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (B : NoiseSet) (hB : 0 < volume.real B.carrier) (t : ℝ≥0)
    (ht : ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ)) :
    let V := newWhite W t
    ∀ᵐ ω ∂P, ∀ u,
      atState r μ (t+u) (whiteRecord W ω) =
        (r (atState r μ t (whiteRecord W ω),whiteRecord V ω)).val u ∧
      atState r μ (t+u) (edit B (whiteRecord W ω)) =
        (r (atState r μ t (edit B (whiteRecord W ω)),whiteRecord V ω)).val u := by
  obtain ⟨g,mg,hg,h⟩ := same_future W hξ hγ hr μ B hB t ht
  filter_upwards [(Strong.white_record_shift W t).trans hg,
    ae_of_ae_map (white_meas W).aemeasurable h] with ω hω ha u
  change whiteRecord (newWhite W t) ω = g (whiteRecord W ω) at hω
  rw [hω]
  exact ⟨congrArg (fun x : Strong.Cad => x.val u) ha.2.1,
    congrArg (fun x : Strong.Cad => x.val u) ha.2.2⟩

end DotCM.Mix
#check @DotCM.Mix.gaussian_source_at_cut
#print axioms DotCM.Mix.gaussian_source_at_cut
#check @DotCM.Mix.gaussian_post_cut
#print axioms DotCM.Mix.gaussian_post_cut
