import DotBias6.WProbeCut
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


variable {r : ℝ≥0} {G : Set Ω} {Q : Measure Ω}

theorem stopped_probe_bound [IsProbabilityMeasure Q] (hac : Q ≪ P)
    (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (hr : r ≤ T) (hz : ∀ s ≤ r, ∀ ω y, H s ω y = 0) (hG : MeasurableSet[F r] G)
    {τ : Ω → ℝ≥0} (ρ : ℕ → Ω → WithTop ℝ≥0)
    (hn : ∀ n, ρ n ≤ energyStop H n)
    (hm : ∀ n a, Martingale (stoppedProcess (scalarProbe W p l J a) (ρ n)) F Q)
    (he : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, timeCap (ρ n ω) T = τ ω) :
    (∫⁻ ω in G, ENNReal.ofReal ((shiftedScalar W p l J (τ ω) ω)^2) ∂Q)
      ≤ 8 * ∫⁻ ω in G, pathEnergy H T ω ∂Q := by
  let f := fun n ω => ENNReal.ofReal ((shiftedScalar W p l J (timeCap (ρ n ω) T) ω)^2)
  have hb (n : ℕ) := scalarProbe_square hac p l hr hz hG n (hn n) (hm n)
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (f := f) (u := atTop)
    (fun n => scalarProbe_square_meas p l (hm n) T)).trans ?_)
  · filter_upwards [ae_restrict_of_ae he] with ω hw
    exact le_of_eq ((tendsto_const_nhds.congr' (hw.mono fun n h =>
      congrArg (fun s => ENNReal.ofReal ((shiftedScalar W p l J s ω)^2)) h.symm)).liminf_eq.symm)
  · exact liminf_le_of_frequently_le (Frequently.of_forall hb)

theorem white_shifted_square    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (hr : r ≤ T) (hz : ∀ s ≤ r, ∀ ω y, H s ω y = 0) (hG : MeasurableSet[F r] G)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : ∀ ω, τ ω ≤ T) :
    let Q := Bias.law P (ratio X Y d) T
    let J := whiteShiftField (whiteRelative A ξ γ X Y u v)
    (∫⁻ ω in G, ENNReal.ofReal ((shiftedScalar W p l J (τ ω) ω)^2) ∂Q)
      ≤ 8 * ∫⁻ ω in G, pathEnergy H T ω ∂Q := by
  intro Q J
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ : IsProbabilityMeasure Q := by
    obtain ⟨hm,hp,h0,_⟩ := white_ratio hx hy ho hd he
    exact Bias.probability hm hp h0 T
  let U := whiteStage (ratio X Y d) J T
  let ρ := fun n => min (min (U n) (energyStop H n)) (fun ω => (τ ω : WithTop ℝ≥0))
  obtain ⟨hs,_,_,hc⟩ := white_stages hx hy ho hd he T
  have hu (n) : IsStoppingTime F (ρ n) :=
    ((hs n).min (p.isStoppingTime_energyStop n)).min hτ
  have hn (n) : ρ n ≤ energyStop H n :=
    fun ω => (min_le_left (min (U n ω) (energyStop H n ω)) _).trans (min_le_right ..)
  refine stopped_probe_bound hac p l hr hz hG ρ hn ?_ ?_
  · intro n a
    have hh : ρ n ≤ U n := fun ω => (min_le_left (min (U n ω) (energyStop H n ω)) _).trans (min_le_left ..)
    exact white_scalar_probe hx hy ho hd he T (k := (n:ℝ)+2)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (hu n) (fun ω => (hh ω).trans (min_le_left ..))
      n (fun ω => (hh ω).trans (min_le_right ..)) p l (hn n) a
  · filter_upwards [hc,hac.ae_le (l.isLocalizingSequence p).tendsto_top] with ω hw hg
    filter_upwards [hw,hg.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n he' hg'
    apply WithTop.coe_injective
    rw [cap_coe]
    change min (↑T) (min (min (U n ω) (energyStop H n ω)) (↑(τ ω))) = ↑(τ ω)
    rw [show U n ω = ↑T from he',min_eq_left hg'.le,
      min_eq_right (WithTop.coe_le_coe.mpr (ht ω)),min_eq_right (WithTop.coe_le_coe.mpr (ht ω))]

#print axioms stopped_probe_bound
#print axioms white_shifted_square
end DotBias6
