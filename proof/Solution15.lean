import Zero15
import Unified.DotTakeover.OriginalClock05
import Unified.DotTakeover.OriginalState05
import Unified.Theory15.MixedMassSuperMain
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

open Unified.Local16.Original05 Unified.Theory15
variable (S : PowerData μ F γ ν X u)
include S

theorem mass_and_jump :
    (∀ t, (∫⁻ o, (X t o : Measure ℝ) univ ∂μ) ≤ ν.mass) ∧
    Positive μ X := by
  cases S with
  | gaussian W H =>
    have q := white_power_equation H
    exact ⟨(mixed_mass_supermartingale (d:=.white W) (c:=.power)
      (μ:=ν) (X:=X) (u:=u) (γ:=γ) q).2.2.1,
      equation_positive (L:=.white W) (c:=.power) (μ:=ν) (u:=u) (γ:=γ) q⟩
  | stable d N H =>
    have q := marked_power_equation H
    exact ⟨(mixed_mass_supermartingale (d:=.marked N) (c:=.power)
      (μ:=ν) (X:=X) (u:=u) (γ:=γ) q).2.2.1,
      equation_positive (L:=.marked N) (c:=.power) (μ:=ν) (u:=u) (γ:=γ) q⟩

theorem weak_zero (hn : ν = 0) : ∀ᵐ o ∂μ, ∀ t, X t o = 0 := by
  subst ν
  exact zero_start (branchPath S) (by simpa using (mass_and_jump S).1)

theorem all_absorb : ∀ᵐ o ∂μ, Absorbs X o := by
  by_cases hn : ν = 0
  · exact (weak_zero S hn).mono fun o h s t _ _ => h t
  exact separated_live S hn

theorem all_safe :
    ∀ᵐ o ∂μ, ∀ t : ℝ, 0 < t → LeftMeasure X o t = 0 →
      (X t.toNNReal o : Measure ℝ) = 0 := by
  by_cases hn : ν = 0
  · filter_upwards [weak_zero S hn] with o ho
    intro t _ _
    rw [ho];rfl
  cases S with
  | gaussian W H =>
    filter_upwards [H.paths.gaussian rfl] with o ho t _ e
    exact (gaussian_order ho t).symm.trans e
  | stable d N H =>
    exact stable_no_revive ((SHEClosed.Actual.Regularity.stable_iff hn).mpr H)

theorem all_jumps : ∀ᵐ o ∂μ, JumpLaw X o := by
  filter_upwards [(mass_and_jump S).2,all_safe S] with o ho hs t ht
  obtain ⟨Δ,e⟩ := ho.2 t.toNNReal (Real.toNNReal_pos.mpr ht)
  refine ⟨?_,hs t ht⟩
  rw [← e]
  exact le_add_of_nonneg_left (show 0 ≤ Δ.toMeasure from bot_le)

theorem all_sq (T : ℝ≥0) :
    ∀ᵐ o ∂μ, Integrable (en u 2 o) (Unified.Clock.spaceTime T) := by
  by_cases hn : ν = 0
  · exact zero_sq (branchPath S) (weak_zero S hn) T
  cases S with
  | gaussian W H =>
    exact (Unified.Conv.gaussian_l2 ((SHEClosed.Actual.Regularity.gaussian_iff hn).mpr H)).mono
      fun o ho => square_en (ho T)
  | stable d N H =>
    exact (Unified.Conv.stable_l2 ((SHEClosed.Actual.Regularity.stable_iff hn).mpr H)).mono
      fun o ho => square_en (ho T)

theorem all_clock (T : ℝ≥0) :
    ∀ᵐ o ∂μ, Integrable (en u (alpha S*γ) o) (Unified.Clock.spaceTime T) := by
  have j := branch_clock_nonneg S
  cases S with
  | gaussian W H => exact (H.clock T).mono fun _ h => raw_en H.paths.predictable j h
  | stable d N H => exact H.global_clock.mono fun _ h => raw_en H.paths.predictable j (h T)

include ha in
theorem realized_paths (T : ℝ≥0) :
    ∃ D : PathData Ω, IsSFiniteKernel D.m ∧ D.T = T ∧
      (∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a (alpha S*γ) T o) ∧
      ∀ᵐ o ∂μ, pathLaw P D (a:=a) (LeftMeasure X) o := by
  obtain ⟨D,hk,ht,hv⟩ := weak_version (branchPath S) ha (branch_clock_nonneg S)
    (all_clock S T) (all_sq S T)
  refine ⟨D,hk,ht,hv,?_⟩
  filter_upwards [hv,(branchPath S).cadlag,all_jumps S,all_absorb S] with o ho cy jp ab
  exact path_of_solution P ha (branch_clock_nonneg S) ho.1 ho.2 cy jp ab
