import Heat15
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
open Unified.DotTakeover.CertificateNoise14
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

open Unified.NGL
def heat_sum (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω) (x h : ℝ)
    (s j₀ w b₀ : Polynomial ℝ) (v : Ω × ℝ) :=
  physicalHeat X u (Bsharp P.x₀ P.β s) 0 P.c h P.k x v +
  physicalHeat X u (Bsharp P.x₀ P.β j₀) 2 P.c h P.k x v +
  physicalHeat X u (Bsharp P.x₀ P.β w) 1 P.c h P.k x v -
  physicalHeat X u (Bsharp P.x₀ P.β b₀) 3 P.c h P.k x v

theorem add_four (a b c d j k l m n : ℝ) (e : n = j+k+l-m) :
    (a+j)+(b+k)+(c+l)-(d+m) = (a+b+c-d)+n := by rw [e];ring

include ha in
theorem temporal_noise (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ)
    (hh : a ≤ h) (x : ℝ) (i : ℕ) (T : ℝ≥0) :
    let κ := stopped μ (shapeStop X u a (alpha S*γ) (i+1) T T)
    ∀ᵐ v ∂κ, certificateTemporalGenerator S P.x₀ P.β P.c h P.k x s j₀ w b₀ v =
      heat_sum P X u x h s j₀ w b₀ v + P.physicalNoise AA (leftField u v) x h := by
  intro κ
  by_cases nz : ν = 0
  · have init := (branchPath S).initial
    rw [nz] at init
    have e : κ = 0 := (immediate (u:=u) (A:=a) (j:=alpha S*γ) (Nat.succ_pos i) T T init).2
    rw [e]
    simp
  have val := inserted_value P s j₀ w b₀ f hj (ha.trans_le hh) x
  have hpre := pre_left (branchPath S) (shapeStop X u a (alpha S*γ) (i+1) T T)
  dsimp only [κ]
  cases S with
  | gaussian W H =>
    have g := (SHEClosed.Actual.Regularity.gaussian_iff nz).mpr H
    have e := (gaussian_inserted_temporal g a ha (Nat.succ_pos i) T T hh P.cp P.k x
      P.exact_xmem P.exact_beta s j₀ w b₀ (P.test AA) _ _ val).2.2
    change P.α = 2 at pa
    change P.j = 2*γ at pj
    filter_upwards [hpre,e] with v hv eq
    rw [physicalNoise,dif_neg (not_lt.mpr pa.ge),physG,pj,← hv]
    unfold certificateTemporalGenerator heat_sum
    simp only [Unified.DotTakeover.StoppedShapeAll.generator,Unified.NGL.generator]
    exact add_four _ _ _ _ _ _ _ _ _ eq
  | stable d N H =>
    have g := (SHEClosed.Actual.Regularity.stable_iff nz).mpr H
    have e := (stable_inserted_temporal g a ha (Nat.succ_pos i) T T hh P.cp P.k x
      P.exact_xmem P.exact_beta s j₀ w b₀ (P.test AA) _ _ val).2.2
    change P.α = d.val at pa
    change P.j = d.val*γ at pj
    have lt := pa.trans_lt d.property.2
    have dex : (⟨P.α,P.a1,lt⟩ : Unified.Stable.Index) = d := Subtype.ext pa
    filter_upwards [hpre,e] with v hv eq
    rw [physicalNoise,dif_pos lt,dex,physJ,pj,← hv]
    unfold certificateTemporalGenerator heat_sum
    simp only [Unified.DotTakeover.StoppedShapeAll.generator,Unified.DotTakeover.StableFinal.generator]
    exact add_four _ _ _ _ _ _ _ _ _ eq
