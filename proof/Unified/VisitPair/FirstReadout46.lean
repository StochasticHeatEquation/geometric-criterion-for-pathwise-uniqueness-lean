import Unified.VisitPair.FirstCounter46
import OriginalL33

/-! Optional L33 readout on exactly the same physical pairs and their
time-two mass-biased laws. No choice of a new sequence is made. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.VisitPair.FirstSampling
open Local16
open Local17.Physical (powerIndex)
open G23.Sampling
open ManyLog (unitTime unitTime_pos)
universe w j
set_option maxHeartbeats 1200000
variable {α γ H C₂ c C D : ℝ}

/-- Conditional terminal-interval bound, written in ManyLog variables. -/
def TerminalReading (q : ManyLog.Pair.{w} α γ) (p B : ℝ) : Prop :=
  ∀ s h : ℝ≥0, 0 < h → s+h ≤ 2 → ∀ y : ℝ,
    IsProbabilityMeasure q.Q ∧
    q.Q[fun ω => Real.exp (-(ManyLog.ball (q.Y (s+h) ω) y (Real.sqrt h) /
        (h:ℝ)^(powerIndex α γ + 1/2))) | q.F s] ≤ᵐ[q.Q]
      fun ω => B * (1 + (h:ℝ)^(-powerIndex α γ) * ManyLog.heat (q.Y s ω) h y)^(-p)

theorem same_pair_readout (ok : RootAux.Admissible α γ) (p : ℝ) (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ManyLog.Pair.{w} α γ, TerminalReading q p B := by
  obtain ⟨B,hB,readout⟩ := TerminalInterval.IndependentL33.paper.{w}
    ok.lower ok.upper ok.power ok.sub p hp
  refine ⟨B,hB,?_⟩
  intro q
  have ip : IsProbabilityMeasure q.π₀.toMeasure := by
    constructor
    rw [← FiniteMeasure.ennreal_mass,q.π_prob,ENNReal.coe_one]
  have init : (q.base+q.inc).toMeasure =
      q.base.toMeasure + ENNReal.ofReal q.m • q.π₀.toMeasure := by
    rw [FiniteMeasure.toMeasure_add,q.inc_eq,FiniteMeasure.toMeasure_smul]
    rfl
  exact readout q.input q.coef.ξ q.coef.pos q.coef.A q.coef.interval
    q.coef.bounded q.coef.full q.m q.m_pos q.π₀.toMeasure q.base (q.base+q.inc) init
    q.X q.Y q.x q.y q.upper q.lower

/-- Joint use for the main argument. The observation window and the
readout constant are fixed before D, the other lists and the sequence. -/
theorem first_sampling_with_readout (d : ManyLog.Data α γ) (hH : 32 ≤ H)
    (C₂ p : ℝ) (hp : 0 < p) :
    ∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 < B ∧ FirstWindow.{w} α γ H C₂ c C ∧
    ∀ D : ℝ, 1 ≤ D → ∀ extra : ℕ → List Profile.{w+1},
    ¬ ManyLog.LogGain.{w} α γ d.C d.G →
    ∃ q : ℕ → ManyLog.Pair.{w} α γ,
      ManyLog.Sampling d q ManyLog.cap ∧ ManyLog.MaxSmall q ∧
      (∀ n, TerminalReading (q n) p B) ∧
      (∀ i, ManyLog.Small q (extra i)) ∧
      (∀ n, ∀ i ≤ n, FirstAt.{w} (q n).coef γ (unitTime D i)
        H C₂ c C (rate n*(q n).m)) ∧
      (∀ i, FirstRate q (unitTime D i) H C₂ c C) ∧
      ∀ I : Finset ℕ, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, ∀ i ∈ I, c * ancestor (q n) (ManyLog.h i) (unitTime D i) H C₂ - r n ≤
          observed (q n) (ManyLog.h i) (unitTime D i) H (c/2) C := by
  obtain ⟨B,hB,readout⟩ := same_pair_readout.{w} d.admissible p hp
  obtain ⟨c,C,hc,hC,win,seq⟩ := first_sampling_from_failure.{w} d hH C₂
  refine ⟨c,C,B,hc,hC,hB,win,?_⟩
  intro D hD extra fail
  obtain ⟨q,sample,tail,other,first,ord,events⟩ := seq D hD extra fail
  exact ⟨q,sample,tail,fun n => readout (q n),other,first,ord,events⟩

end Unified.VisitPair.FirstSampling
