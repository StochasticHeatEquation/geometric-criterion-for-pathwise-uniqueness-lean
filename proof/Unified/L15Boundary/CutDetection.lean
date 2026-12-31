import Unified.L15Boundary.CutRun

/-! Uniform constants for all small meshes, all permitted regularizations
and the two signs, using only the positive one-cut lower estimate. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEUnified.PairFive.Repair
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
universe w
variable {q H a β K A D α γ b c C c₂ p₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
    {μ : State}

variable {ξ R k : ℝ}

set_option maxHeartbeats 3600000 in
theorem detection_cut_only {ι : Type v}
    (hα : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (power : k = (3-α)/(2*(α-α*γ))) (scale : a = k + 1/2)
    (hH : a < H) (gap : q * H < β)
    (z : ι → Stage.{u,w} q H a β K A D hq hk)
    (X : ∀ i, Paths.Process (z i).Ω)
    (θ : ∀ i, labels (z i).h → (z i).Ω → (z i).Ω)
    (ξ₀ R₀ : ℝ → ℝ) {c₀ s : ℝ}
    (hb : 0 < b) (hA : 0 < A) (hc : 0 < c₀) (hC : 0 < C)
    (h₂ : 0 < c₂) (hp : 0 < p₀) (hs : 0 < s)
    (data : ∀ i, (z i).h < s →
      CutRun (z i) μ (X i) (θ i) α γ (ξ₀ (z i).h) (R₀ (z i).h) k b (c₀/2) C c₂ p₀) :
    0 < c₀/2 ∧ 0 < C ∧ 0 < terminalCost (c₀/2) H * A ∧ 0 < c₂*b*p₀ ∧
    0 < c₀/2 * (1/2:ℝ)^H ∧
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ ≤ 1/8 ∧ δ < s ∧
      ∀ i, (z i).h ≤ δ →
        ReadCuts (z i) (X i) (θ i) (c₀/2) C (terminalCost (c₀/2) H * A) (c₂*b*p₀) ∧
        (z i).both (c₀/2) C L := by
  have top : 0 < 3-α := by linarith [hα.2]
  have bot : 0 < α-α*γ :=
    sub_pos.mpr (mul_lt_of_lt_one_right (zero_lt_one.trans hα.1) hγ.2)
  have ha : 0 < a := by
    rw [scale,power]
    positivity
  have hc' := half_pos hc
  obtain ⟨L,r,hL,hr,small,applyMoment⟩ :=
    detection_moment.{u,w} (A := A) (D := D) hq ha hH gap hk hc'
  have short : min r (s/2) < s := lt_of_le_of_lt (min_le_right ..) (half_lt_self hs)
  refine ⟨hc',hC,mul_pos (terminalCost_pos hc' H) hA,by positivity,by positivity,
    L,min r (s/2),hL,lt_min hr (half_pos hs),(min_le_left ..).trans small,short,?_⟩
  intro i hi
  have run := data i (lt_of_le_of_lt hi short)
  have cuts := run.read hα hγ hb hc' (ha.trans hH) h₂ hp
  refine ⟨cuts,?_⟩
  let Z := z i
  letI := Z.m
  letI := Z.pr
  letI := Z.fc
  letI := Z.rc
  letI : Fintype (labels Z.h) := (finite_labels Z.hh).fintype
  intro sign
  have me := cuts.meas sign
  exact applyMoment Z.h Z.hh (le_min_iff.mp hi).1 Z.α Z.hα Z.uα C (Z.d sign)
    (Z.time sign) (Z.centre sign) (Z.tests sign) me (run.driver sign me) (Z.pack sign)

end SHEUnified.PairFive.Restart
