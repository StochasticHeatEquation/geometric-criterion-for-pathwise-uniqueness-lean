import DotBias6.WhiteThree
import DotBias6.WhiteStopMove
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

theorem cut_bound (W : WhiteNoise P F) {Z : ℝ≥0 → Ω → ℝ}
    {H : Theory05.Walsh.Field Ω} (p : PredictableField F H) (n : ℕ)
    (hs : IsStoppingTime F σ) (ht : ∀ ω, σ ω ≤ ↑T) (hn : σ ≤ energyStop H n)
    (j : PredictableField F (stopField σ H)) (f : LocallySquareIntegrable P (stopField σ H))
    {k : ℝ} (hk : 1 < k)
    (hb : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 1/k ≤ Z r ω ∧ Z r ω ≤ k)
    (he : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, log (Z r ω) =
      localIntegral W j f r ω - realEnergy (stopField σ H) r ω / 2) :
    Bounded (stoppedProcess (localIntegral W j f) σ)
      (stoppedProcess (realEnergy (stopField σ H)) σ) F P (log k + n) := by
  have hg : Global P (stopField σ H) := by
    rw [← stopField_stopField hn]
    exact stopField_memLp hs (p.memLp_energyStop n)
  obtain ⟨hm,hc⟩ := (scalar W).stopped j f hs (stopField_memLp hs hg)
  obtain ⟨hu,hz,_⟩ := localIntegral_spec W j f
  obtain ⟨hq,_,hr,_⟩ := localIntegral_bracket W j f
  have hlo := Real.log_nonneg hk.le
  refine ⟨hm,hc,zero_stop hz _,zero_stop hq _,add_nonneg hlo (Nat.cast_nonneg _),?_⟩
  filter_upwards [hr,hb,he] with ω h hZ hE
  refine ⟨path_stop (hu.1 ω) _,path_stop h.2.1 _,h.1.comp (cap_mono (σ ω)),?_⟩
  intro t
  let r := timeCap (σ ω) t
  have hr' : r ≤ (σ ω).untopA :=
    WithTop.untopA_mono ((ht ω).trans_lt (WithTop.coe_lt_top T)).ne (min_le_right ..)
  have hq0 : 0 ≤ realEnergy (stopField σ H) r ω := ENNReal.toReal_nonneg
  have hq1 : realEnergy (stopField σ H) r ω ≤ n := energy_real_cap H n hn r ω
  have h0 := one_div_pos.mpr (zero_lt_one.trans hk)
  have h1 := Real.log_le_log h0 (hZ _ hr').1
  rw [one_div,Real.log_inv] at h1
  have h2 := Real.log_le_log (h0.trans_le (hZ _ hr').1) (hZ _ hr').2
  have h3 := hE _ hr'
  change |localIntegral W j f r ω| ≤ _ ∧ |realEnergy (stopField σ H) r ω| ≤ _
  rw [abs_le,abs_of_nonneg hq0]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

#print axioms cut_bound
end DotBias6
