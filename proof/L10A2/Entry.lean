import L10A2.OneMass
import L10A2.Density

/-! A2 only. Conditional on the two actual one-emission heat identities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

open Unified.Stable Unified.Couple.Lip Unified.Tail SHEUnified.R2
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {U : Set ℝ} {δ L : ℝ} {a : Index}
    {c x y : ℝ≥0 → Ω → ℝ → ℝ}

theorem from_one_mass [IsFiniteMeasure M] [IsFiniteMeasure N]
    (hδ : 0 < δ) (hs : OneMass D r T) (hs' : OneMass E r T) (hr : tail a δ * L ≤ r)
    (hU : MeasurableSet U) (hB : Bornology.IsBounded U) (hc : Multiplier F U c L)
    (hn : ∀ s ω z, 0 ≤ c s ω z) (hx : PredictableField F x) (hy : PredictableField F y)
    (hDE : nested D E) (hMN : M ≤ N) (ω : Ω)
    (hu : MemLp (slice x ω) 2 (Clock.spaceTime T))
    (hv : MemLp (slice y ω) 2 (Clock.spaceTime T))
    (h : Original D M T a δ (slice c ω) (slice x ω))
    (h' : Original E N T a δ (slice c ω) (slice y ω)) :
    (∀ᵐ p ∂box T univ, 0 ≤ x p.1 ω p.2 ∧ x p.1 ω p.2 ≤ y p.1 ω p.2) ∧
    ∀ S ≤ T, ∀ R ∈ ringSets, 0 ≤ frozenRead D M a S U δ c x (oneSet R) ω ∧
      frozenRead D M a S U δ c x (oneSet R) ω ≤ frozenRead E N a S U δ c y (oneSet R) ω := by
  exact frozen_order hδ (single_of_oneMass hs) (single_of_oneMass hs') hr hU hB hc hn hx hy
    hDE hMN ω hu hv h h'

end Unified.Theory11.BandClosure.A2
end
