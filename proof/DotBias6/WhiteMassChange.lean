import DotBias6.WhiteGaussianQ
import DotBias6.WhiteMass
import DotBias6.WhiteQPaths
import DotBias6.WhiteTail
import Unified.Theory05.ProductJoint
import Unified.Local16.Relative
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

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}

def WhiteMassChange (W : WhiteNoise P F) (A : Set ℝ) (ξ γ d : ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (T : ℝ≥0) : Prop :=
  let Z := ratio X Y d
  let Q := Bias.law P Z T
  let R := whiteRelative A ξ γ X Y u v
  let H := whiteShiftField R
  let B := whiteClock A ξ γ X Y u v T
  let L := whiteLog A ξ γ d X Y u v T
  let ρ := fun n => liftStop T (whiteStage Z H T n)
  IsProbabilityMeasure Q ∧
  (∀ᵐ ω ∂Q, ∃ c : ℝ, 0 < c ∧ ∀ t ≤ T, c ≤ massDifference X Y ω t ∧
      c ≤ Function.leftLim (massDifference X Y ω) t) ∧
  (∀ s ≤ T, ∀ E : Set Ω, MeasurableSet[F s] E → ∀ r : ℝ, 0 ≤ r →
      Q (E ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
        ENNReal.ofReal r * Q E) ∧
  (∀ s t, s < t → t ≤ T → ∀ E : Set Ω, MeasurableSet[F s] E →
    ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ ω in E, normalized X Y t g ω ∂Q) =
        ∫⁻ ω in E, normalized X Y s (heatBorel ((t:ℝ)-s) g) ω ∂Q) ∧
  PredictableField F R ∧ (∀ t ω y, 0 ≤ R t ω y) ∧
  (∀ᵐ ω ∂Q, ∀ t, pathEnergy R (min t T) ω ≠ ∞) ∧
  (∀ t ≤ T, ∀ ω, log (Z t ω) = L t ω + 1 * B t ω) ∧
  IsStronglyPredictable F (fun t ω => 2 * B t ω) ∧
  (∀ᵐ ω ∂Q, L 0 ω = 0 ∧ Continuous (fun t => L t ω) ∧ B 0 ω = 0 ∧
    Monotone (fun t => B t ω) ∧ Continuous (fun t => B t ω)) ∧
  IsLocalizingSequence F ρ Q ∧
  (∀ n, CutLaws F Q L B (ρ n) ∧ ∀ t, MemLp (stoppedProcess L (ρ n) t) 2 Q) ∧
  WhiteExponential Q F L B T ∧ WhiteTail Q F L B T ∧
  (∀ l : ℝ, 0 < l → Eligible Q Z T 2 l) ∧
  (∀ ι (D : Fin ι → NoiseSet),
    let M := Theory05.Walsh.shifted W D H
    let N := fun i => cap (M i) T
    (∀ i r ω, √2 * observations W D i (min r T) ω =
      √2 * N i r ω + 2 * cov (mask (D i)) R (min r T) ω) ∧
    (∀ i, Adapted F (N i) ∧ N i 0 = 0 ∧ ∀ᵐ ω ∂Q, Continuous (fun r => N i r ω)) ∧
    (∀ n, (∀ i, Martingale (stoppedProcess (N i) (ρ n)) F Q) ∧
      ∀ i k, Martingale (stoppedProcess
        (fun r ω => N i r ω * N k r ω - clock D i k (min r T)) (ρ n)) F Q) ∧
    ∀ b : Fin ι → ℝ, ∀ s t, s ≤ t → t ≤ T → ∀ E : Set Ω, MeasurableSet[F s] E →
      (Q.restrict E).map (increment M b s t) =
        Q E • gaussianReal 0 ⟨gram (fun i => window (D i) s t) b,gram_nonneg _ _⟩)

theorem white_mass_change    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    WhiteMassChange W A ξ γ d X Y u v T := by
  obtain ⟨hq,hpos,hdown⟩ := white_mass_bias hx hy ho hd he T
  obtain ⟨hp,hn,hf,_,hlog,_⟩ := white_clock_actual hx hy ho hd he T
  obtain ⟨hb,hpaths⟩ := white_Q_paths hx hy ho hd he T
  obtain ⟨hl,hm⟩ := white_local_L hx hy ho hd he T
  refine ⟨hq,hpos,hdown,fun _ _ hst ht _ hE _ hg =>
    white_normalized_heat hx hy ho hd he hst ht hE hg,hp,hn,hf,hlog,hb,hpaths,hl,hm,
    white_exponential hx hy ho hd he T,white_tail hx hy ho hd he T,
    white_eligible hx hy ho hd he T,?_⟩
  intro ι D M N
  obtain ⟨hs,hreg,_,hc⟩ := white_noise_Q hx hy ho hd he T D
  exact ⟨hs,hreg,hc,fun b _ _ hst ht _ hE =>
    white_gaussian_Q hx hy ho hd he T D b hst ht hE⟩

#print axioms white_mass_change
end DotBias6
