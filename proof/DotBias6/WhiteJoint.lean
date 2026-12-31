import DotBias6.WhiteDriver
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

theorem white_driver_joint
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let K := whiteDriver c γ d u v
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
  intro Z K
  obtain ⟨hm,hn,h0,_⟩ := white_ratio hx hy ho hd he
  obtain ⟨p,l,hmass⟩ := white_driver_identity hx hy hd he
  obtain ⟨hc,hz,ha,hl,_⟩ := localIntegral_spec W p l
  obtain ⟨hq,hp,hr,hs⟩ := localIntegral_bracket W p l
  have hr' := hr.mono fun _ h => And.intro h.1 h.2.1
  refine ⟨terminal_density hm T h0 (hn.mono fun _ h => h T),p,l,hmass,
    fun _ B => joint_of_scalar W p l (scalar W) B,hp,hr',?_⟩
  exact Grid.simultaneous_correct hz hq (fun t => (ha t).measurable)
    (fun t => (hp.stronglyAdapted t).measurable) (ae_of_all _ hc.1) hr' hl hs

#check @white_driver_joint
#print axioms white_driver_joint
end DotBias6
