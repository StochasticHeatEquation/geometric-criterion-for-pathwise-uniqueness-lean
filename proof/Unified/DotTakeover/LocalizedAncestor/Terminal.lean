import Unified.DotTakeover.LocalizedAncestor.Grid
import Unified.Hit27.HitReader27
import Unified.Hit27.HitMotion27
import Unified.Laplace30.Biased
import Unified.Laplace30.LawInputs

/-! Ordinary terminal losses on the physical regularizations.
The errors are chosen before the finite starts, increments and center.
The two coupled trajectories and the ordinary laws all use the same input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000

open Unified.Local16
open Unified.Local17.Physical (powerIndex)
universe v
def increment (m : ℝ) (π₀ : ProbabilityMeasure ℝ) : State :=
  m.toNNReal • π₀.toFiniteMeasure

theorem increment_mass {m : ℝ} (hm : 0 < m) (π₀ : ProbabilityMeasure ℝ) :
    Laplace30.mass (increment m π₀) = m := by
  unfold Laplace30.mass increment
  rw [FiniteMeasure.toMeasure_smul, measureReal_def, smul_apply]
  change ((m.toNNReal : ℝ≥0∞) * (π₀ : Measure ℝ) univ).toReal = m
  rw [measure_univ, mul_one, ENNReal.coe_toReal, Real.coe_toNNReal _ hm.le]

structure Trial (α γ : ℝ) where
  Ω : Type v
  [ms : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 ms
  [complete : F.IsComplete P]
  [right : F.IsRightContinuous]
  d : ClockRoot.Driver P F α
  b : Strong.Fixed α
  μ : State
  m : ℝ
  hm : 0 < m
  π₀ : ProbabilityMeasure ℝ
  X : Paths.Process Ω
  Y : Paths.Process Ω
  x : Paths.Field Ω
  y : Paths.Field Ω
  upper : SchemePath d b.scheme γ (μ + increment m π₀) X x
  lower : SchemePath d b.scheme γ μ Y y

attribute [instance] Trial.ms Trial.prob Trial.complete Trial.right

variable {α γ : ℝ}

def Trial.Q (A : Trial α γ) : Measure A.Ω := Bias.law A.P (ratio A.X A.Y A.m) 2

theorem Trial.law (A : Trial α γ) : IsProbabilityMeasure A.Q ∧ Regular A.Q A.X A.Y := by
  have h := from_dynamics (b:=A.b) A.upper A.lower (by rw [increment_mass A.hm]; exact A.hm)
  dsimp only at h
  rw [increment_mass A.hm] at h
  exact h

instance (A : Trial α γ) : IsProbabilityMeasure A.Q := A.law.1


def terminalTest (N : ℕ) (k y : ℝ) := Laplace30.intervalTest y (scale N) k

theorem terminal_literal (N : ℕ) (k y x : ℝ) :
    terminalTest N k y x =
      (Metric.ball y (Real.sqrt (scale N))).indicator (fun _ => (1:ℝ)) x / scale N^(k+1/2) := by
  unfold terminalTest Laplace30.intervalTest
  by_cases h : x ∈ Metric.ball y (Real.sqrt (scale N))
  · rw [indicator_of_mem h,indicator_of_mem h,Real.rpow_neg (scale_pos N).le]
    exact (one_div _).symm
  rw [indicator_of_notMem h,indicator_of_notMem h,zero_div]

abbrev Laws := ℕ → ℝ≥0 → Laplace30.Terminal

def Ordinary (S : ℕ → Trial α γ) (K : Laws) : Prop :=
  ∀ n, Hit27.Realized (S n).d (S n).b γ (K n)

theorem loss_nonneg {A : Trial α γ} {K : ℝ≥0 → Laplace30.Terminal}
    (law : Hit27.Realized A.d A.b γ K) (t : ℝ≥0) (N : ℕ) (k y : ℝ) (μ ν : State) :
    0 ≤ Laplace30.delta (K t) (terminalTest N k y) μ ν := by
  obtain ⟨X,u,hx,ex⟩ := law (μ+ν)
  obtain ⟨Y,v,hy,ey⟩ := law μ
  have ho := Strong.pathwise_order (b:=A.b) hy hx
    (by rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl)
  have hf : Laplace30.Test (terminalTest N k y) (scale N^(-(k+1/2))) :=
    Laplace30.interval_test (scale_pos N)
  have mx : Measurable (X t) := (Laplace30.scheme_data hx).adapted.measurable
  have my : Measurable (Y t) := (Laplace30.scheme_data hy).adapted.measurable
  have mp : StronglyMeasurable (Laplace30.payoff (terminalTest N k y)) :=
    hf.obs_meas.neg.exp.stronglyMeasurable
  rw [Laplace30.delta,sub_nonneg,Laplace30.value,Laplace30.value,← ex,← ey,
    integral_map_of_stronglyMeasurable mx mp,integral_map_of_stronglyMeasurable my mp]
  exact integral_mono_ae (Hit27.payoff_integrable mx hf) (Hit27.payoff_integrable my hf)
    (ho.mono fun _ le => hf.payoff_decreasing (le t))

def upperLoss (K : Laws) (k C : ℝ) (N i n : ℕ) (e : ℝ) : Prop :=
  ∀ y : ℝ, |y| ≤ 1 → Hit27.ShortError (K n (scale i).toNNReal)
    (terminalTest N k y) (scale i) (k+1/2) C e

/-- The hypothesis allows a distinct sequence at each duration. -/
def TerminalLoss (S : ℕ → Trial α γ) (K : Laws) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ i ∈ Finset.Icc 3 N, ∃ e : ℕ → ℝ,
    (∀ n, 0 ≤ e n) ∧ Tendsto (fun n => e n / (S n).m) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, upperLoss K (powerIndex α γ) C N i n (e n)

/-- A single o(m) for the entire fixed N grid, with both sides of short-laplace. -/
def GridLoss (S : ℕ → Trial α γ) (K : Laws) (C : ℝ) : Prop :=
  let k := powerIndex α γ
  ∀ N : ℕ, ∃ e : ℕ → ℝ,
    (∀ n, 0 ≤ e n) ∧ Tendsto (fun n => e n / (S n).m) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ i ∈ Finset.Icc 3 N, ∀ y : ℝ, |y| ≤ 1 → ∀ μ ν : State,
      let Q := K n (scale i).toNNReal
      let f := terminalTest N k y
      0 ≤ Laplace30.delta Q f μ ν ∧ Laplace30.delta Q f μ ν ≤
        Laplace30.value Q f μ * (C * scale i ^ (-(k+1/2)) * Laplace30.mass ν + e n)

theorem fixed_grid {S : ℕ → Trial α γ} {K : Laws} {C : ℝ}
    (law : Ordinary S K) (loss : TerminalLoss S K C) : GridLoss S K C := by
  intro N
  let I := Finset.Icc 3 N
  choose e nn lim ok using (fun i : ↥I => loss N i.val i.property)
  refine ⟨fun n => ∑ i : ↥I, e i n,fun n => Finset.sum_nonneg (fun i _ => nn i n),?_,?_⟩
  · simp_rw [Finset.sum_div]
    simpa using tendsto_finsetSum (f:=fun i n => e i n / (S n).m)
      (a:=fun _ => (0:ℝ)) Finset.univ (fun i _ => lim i)
  filter_upwards [Filter.eventually_all.mpr ok] with n hn i hi y hy μ ν
  let j : ↥I := ⟨i,hi⟩
  have hsum : e j n ≤ ∑ q : ↥I, e q n :=
    Finset.single_le_sum (f:=fun q => e q n) (fun q _ => nn q n) (Finset.mem_univ j)
  refine ⟨loss_nonneg (A:=S n) (law n) _ _ _ _ _ _,?_⟩
  exact (hn j y hy μ ν).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hsum) (Laplace30.value_nn _ _ _))

end Unified.DotTakeover.LocalizedAncestor
