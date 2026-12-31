import MSGFixedScreen
import Unified.DotTakeover.Ancestor.ThresholdPhysical30

/- Direct interface to the L01 grid in duration coordinates i+3.
   This converts a hypothesis at one fixed N. No cofinal thresholds,
   further grids or choice of a smaller regularization are required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.FixedGrid
open Local16 Local16.Strong
open Local16.Window05 (massPower)
open ManyLog (Pair Data Windows Errors)
open Laplace30 (Terminal SchemeTerminal ofFixed)
open Laplace30.Coarse (windowTest)
open AncestorThreshold30 (h duration duration_real J η η_pos integralF integralF_eq)
open AncestorPhysical30 (raw_of_relative realized_terminal)
open DotTakeover.Occupation (OriginalRelativeShort)
open DotTakeover.SampleUpper (ordinary_realized_kernel ordinaryRealizedKernel)
universe w
variable {α γ L e : ℝ} {N : ℕ}
set_option maxHeartbeats 1500000

theorem step_eq (i : ℕ) : h i = ManyLog.h i := by
  rw [h,ManyLog.h,one_div,inv_pow]

/-- This is the fixed N conclusion of L01's fixed_grid_eventually, using
the input coefficient and the supplied leading constant. -/
def SchemeGrid (γ L : ℝ) (N : ℕ) (b : Fixed α) (e : ℝ) : Prop :=
  ∀ i : ℕ, i < N-2 →
    ∀ Q : Terminal, SchemeTerminal.{w} (ofFixed b) γ (duration i) Q →
    ∀ y : ℝ, |y| ≤ 1 →
      OriginalRelativeShort Q (windowTest (J N y) (η α γ N))
        (h (i+3)) (massPower α γ) L e

theorem prices_to_scheme (ok : RootAux.Admissible α γ)
    {p : Pair.{w} α γ} (pr : Prices p L N e) : SchemeGrid.{w} γ L N p.coef e := by
  intro i hi Q hQ y hy
  let K := ordinaryRealizedKernel ok p.input p.coef
  have law : Hit27.Realized p.input p.coef γ K := ordinary_realized_kernel _ _ _
  have eq : Q = K (duration i) := by
    funext μ
    obtain ⟨X,z,hx,hm⟩ := law μ
    exact (hQ.map_B106 ok hx).trans (hm _)
  have cost := pr (i+3) (Finset.mem_Icc.mpr (by omega)) y hy K law
  rw [eq]
  simp only [duration,J,η,step_eq]
  exact cost

/-- Every realization on a driver with this coefficient has the same
cost, including zero increments. No path or driver was used to select e. -/
theorem SchemeGrid.physical {b : Fixed α} (grid : SchemeGrid.{w} γ L N b e)
    (ok : RootAux.Admissible α γ)
    {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} (i : ℕ) (hi : i < N-2)
    (y : ℝ) (hy : |y| ≤ 1) {μ ν : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {v z : Paths.Field Ω}
    (hx : SchemePath D b.scheme γ (μ+ν) X v) (hy' : SchemePath D b.scheme γ μ Y z) :
    let U := integralF P Y (J N y) (η α γ N) (duration i)
    let V := integralF P X (J N y) (η α γ N) (duration i)
    0 ≤ U - V ∧ U - V ≤ U * (L * h (i+3)^(-massPower α γ) * ν.toMeasure.real univ + e) := by
  have law := ordinary_realized_kernel ok D b
  have cost := grid i hi _ (realized_terminal law _) y hy
  rw [← duration_real i] at cost
  have out := raw_of_relative ok law measurableSet_ball (η_pos _ _ _) cost hx hy'
  rw [duration_real] at out
  simp only [integralF_eq]
  exact out

variable {p : ℕ → Pair.{w} α γ}

theorem scheme_of_terminals (ok : RootAux.Admissible α γ) (t : Terminals L N p) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto (fun n => e n / (p n).m) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, SchemeGrid.{w} γ L N (p n).coef (e n) := by
  obtain ⟨a,nn,lim,go⟩ := of_terminals ok t
  exact ⟨a,nn,lim,go.mono fun _ hn => prices_to_scheme ok hn.1⟩

theorem scheme_of_selected {d : Data α γ} {W : Windows} {E : Errors.{w} α γ W}
    {extra : ℕ → List G23.Sampling.Profile.{w+1}}
    (sel : Selected d W E extra p) (N : ℕ) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto (fun n => e n / (p n).m) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, SchemeGrid.{w} γ W.lap N (p n).coef (e n) := by
  obtain ⟨a,nn,lim,go⟩ := of_selected sel N
  exact ⟨a,nn,lim,go.mono fun _ hn => prices_to_scheme d.admissible hn.1⟩

end Unified.ManySamples.FixedGrid
