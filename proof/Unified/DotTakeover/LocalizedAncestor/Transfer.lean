import Unified.DotTakeover.LocalizedAncestor.Terminal
import Unified.DotTakeover.LocalizedAncestor.Limit

/-! Conditional transfer for V8 localized-ancestor-sum-proof.
L01 supplies only the old-center assertion (ancestors-proof). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000

open Unified.Local16
open Unified.Local17.Physical (powerIndex)
variable {α γ : ℝ}

def piBall (S : Trial α γ) (s : ℝ≥0) (x r : ℝ) (ω : S.Ω) : ℝ :=
  (profile (gapState S.X S.Y s ω)).real (Metric.ball x r)

theorem piBall_original (S : Trial α γ) :
    ∀ᵐ ω ∂S.Q, ∀ (s : ℝ≥0) (x r : ℝ),
      piBall S s x r ω =
        ((S.X s ω).toMeasure.real (Metric.ball x r) - (S.Y s ω).toMeasure.real (Metric.ball x r)) /
          ((S.X s ω).toMeasure.real univ - (S.Y s ω).toMeasure.real univ) := by
  have ho := Strong.pathwise_order (b:=S.b) S.lower S.upper
    (by rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl)
  have ac : S.Q ≪ S.P := withDensity_absolutelyContinuous _ _
  filter_upwards [ho.filter_mono ac.ae_le] with ω le s x r
  exact profile_difference S.X S.Y s ω (le s) _

theorem mean_indicator (S : Trial α γ) (h r s B t x : ℝ) :
    mean S.Q S.X S.Y h r s B (t,x) =
      ∫ ω, {w | HeatStart.evolve (S.Y (t-h).toNNReal w) s x ≤ B}.indicator
        (piBall S (t-h).toNNReal x r) ω ∂S.Q := by
  unfold mean raw
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hw : HeatStart.evolve (S.Y (t-h).toNNReal ω) s x ≤ B <;>
    simp [read,window,cut,hw,piBall]

def atCenter (S : Trial α γ) (L C₃ : ℝ) (N : ℕ) (t y : ℝ) :=
  let k := powerIndex α γ
  ∑ i ∈ half N,
    let h := scale i
    let s := (t-h).toNNReal
    h ^ (-(k+1/2)) * ∫ ω, {w | HeatStart.evolve (S.Y s w) h y ≤ C₃*h^k}.indicator
      (piBall S s y (L*Real.sqrt h)) ω ∂S.Q

def sampled (S : Trial α γ) (H₀ D₀ C₂ : ℝ) (N : ℕ) :=
  let k := powerIndex α γ
  ∑ i ∈ half N,
    let h := scale i
    let u := h/D₀
    let r := Real.sqrt u
    u ^ (-(k+1/2)) * ∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
      let s₀ := (t-h).toNNReal
      let A := {w | HeatStart.evolve (S.Y s₀ w) ((2*H₀+4)*u) x ≤ C₂*u^k}
      ∫ ω, A.indicator (piBall S s₀ x r) ω ∂S.Q

theorem center_eq (S : Trial α γ) (L C₃ : ℝ) (N : ℕ) (t y : ℝ) :
    originalSum S.Q S.X S.Y L C₃ (powerIndex α γ) N (t,y) = atCenter S L C₃ N t y := by
  simp only [atCenter,originalSum,old,mean_indicator S]

theorem sampled_eq (S : Trial α γ) (H₀ D₀ C₂ : ℝ) (N : ℕ) :
    localSum S.Q S.X S.Y D₀ H₀ C₂ (powerIndex α γ) N = sampled S H₀ D₀ C₂ N := by
  simp only [localSum,localRead,bracket,times,centers,mean_indicator S,sampled,unitTime]

/-- L01's old-center lower bound. Only the n-error may depend on t or y. -/
def AncestorBound (S : ℕ → Trial α γ) : Prop :=
  ∃ L C₃ c : ℝ, 0 < L ∧ 0 < C₃ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ t ∈ times, ∀ y : ℝ, |y| ≤ 1 → Lower (c*N) (fun n => atCenter (S n) L C₃ N t y)

/-- Fixed-N form for applications choosing the constants before the sequence.
Only the old-center bound at this N is required. -/
theorem localized_at_grid {S : ℕ → Trial α γ} {L C₃ c H₀ D₀ : ℝ} {N : ℕ}
    (hL : 0 < L) (hc : 0 < c) (hH : 32 ≤ H₀) (hD : 2*(2*H₀+4) ≤ D₀)
    (small : ∀ i ∈ half N, 3 ≤ i ∧ (L+1)*Real.sqrt (scale i) ≤ 1)
    (haN : ∀ t ∈ times, ∀ y : ℝ, |y| ≤ 1 → Lower (c*N) (fun n => atCenter (S n) L C₃ N t y)) :
    let k := powerIndex α γ
    Lower (c/2/factor D₀ L k * N) (fun n => sampled (S n) H₀ D₀ (threshold D₀ L C₃ k) N) := by
  intro k
  have hp := factor_pos (by linarith : 0 < D₀) hL k
  let f (n : ℕ) := originalSum (S n).Q (S n).X (S n).Y L C₃ k N
  have hf : Lower (c*N/2) (fun n => ∫ p, f n p ∂domain 1) := by
    apply integrated_lower (by positivity)
    · exact fun n => original_int (S n).law.2 L C₃ k N
    · exact fun n => original_nonneg (S n).Q (S n).X (S n).Y L C₃ k N
    intro t ht y hy
    simp only [f,k,center_eq]
    exact haN t ht y hy
  rw [show c/2/factor D₀ L k * N = c*N/2/factor D₀ L k by ring]
  refine transfer_lower hp hf (fun n => ?_)
  rw [← sampled_eq]
  exact sum_move (S n).law.2 hH hD hL N small

theorem localized_of_ancestors {S : ℕ → Trial α γ} (hanc : AncestorBound S)
    {H₀ D₀ : ℝ} (hH : 32 ≤ H₀) (hD : 2*(2*H₀+4) ≤ D₀) :
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      Lower (c*N) (fun n => sampled (S n) H₀ D₀ C₂ N) := by
  obtain ⟨L,C₃,c,hL,hC,hc,ha⟩ := hanc
  let k := powerIndex α γ
  have dp : 0 < D₀ := by linarith
  have hp := factor_pos dp hL k
  refine ⟨threshold D₀ L C₃ k,c/2/factor D₀ L k,threshold_pos dp hC k,by positivity,?_⟩
  filter_upwards [ha,small_indices L] with N haN small
  exact localized_at_grid hL hc hH hD small haN

def LossHypothesis (S : ℕ → Trial α γ) : Prop :=
  ∃ (K : Laws) (C : ℝ), 0 < C ∧ Ordinary S K ∧ TerminalLoss S K C

/-- The only open implication passed to the conditional theorem.
No localized conclusion appears in this type. -/
def Ancestors (S : ℕ → Trial α γ) : Prop :=
  ∀ (K : Laws) (C : ℝ), 0 < C → Ordinary S K → GridLoss S K C → AncestorBound S

theorem localized_conditional {S : ℕ → Trial α γ} (hanc : Ancestors S)
    (hloss : LossHypothesis S) {H₀ D₀ : ℝ} (hH : 32 ≤ H₀) (hD : 2*(2*H₀+4) ≤ D₀) :
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, c*N - e n ≤ sampled (S n) H₀ D₀ C₂ N := by
  obtain ⟨K,C,hC,law,loss⟩ := hloss
  exact localized_of_ancestors (hanc K C hC law (fixed_grid law loss)) hH hD

end Unified.DotTakeover.LocalizedAncestor
