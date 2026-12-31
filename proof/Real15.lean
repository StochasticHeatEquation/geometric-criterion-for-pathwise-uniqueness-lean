import Expect15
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

variable {φ dh ds dx dxx : Test} {K σ : ℝ}
def adj (P : Gen.Par) (D : PathData Ω) (ha : 0 < a) (A : Suite) (σ : ℝ)
    (φ dh ds dxx : Test) (p : Point Ω) :=
    P.adjoint A σ (atH a p) (lift φ p) (lift dh p) (lift ds p) (lift dxx p)
      ((win P D ha).now p)

theorem adj_l1 [IsSFiniteKernel D.m]
    (ia : Integrable (ca a σ φ dh) dV) (ib : Integrable (cb a ds) dV)
    (ic : Integrable (cc a dxx) dV) :
    Integrable (adj P D ha A σ φ dh ds dxx) dV := by
  let W := win P D ha
  have hs : Measurable W.s := measurable_fst.comp measurable_fst
  have hh : Measurable (atH a : Point Ω → ℝ) :=
    (posH_meas a).comp (measurable_snd.comp measurable_snd)
  obtain ⟨rn,_⟩ := P.path_readable D (fun p : Point Ω => p.1.2) (fun p => p.1.1)
    (atH a) (fun p => p.2.1) (fun _ => posH_pos ha _) (by fun_prop) hs hh (by fun_prop)
  obtain ⟨mp,mt,mf⟩ := P.tests_meas A W.now rn
  obtain ⟨M,_,bd⟩ := P.bounded A
  have h (p : Point Ω) := bd _ (W.now p).nz _ (W.now p).prob
  exact ((bounded_product ia mp M (fun p => (h p).1)).add
    (bounded_product ib mt M (fun p => (h p).2.1))).add
    (bounded_product ic mf M (fun p => (h p).2.2.1))

theorem read_adj [IsSFiniteKernel D.m]
    (ver : ∀ᵐ o ∂μ, Matches D X o)
    (ig : Integrable (adj P D ha A σ φ dh ds dxx) dV) :
    (∫ p, adj P D ha A σ φ dh ds dxx p ∂dV) =
    ∫ y, (∫ t, expected P A μ X a ha σ φ dh ds dxx y.1 y.2 t ∂clockVol D.T)
      ∂(space R).prod (cut a b) := by
  rw [integral_prod_symm _ ig]
  apply integral_congr_ae
  filter_upwards [ig.prod_left_ae] with y e
  rw [integral_prod _ e]
  exact integral_congr_ae (Eventually.of_forall fun t =>
    expect_mean P ha A ver σ φ dh ds dxx y.1 y.2 t)

theorem window_drift (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ)
    (hab : a ≤ b) (hr : 0 ≤ R) (test : TestBox a b R T φ dh ds dx dxx K)
    (sign : P.ShapeSign AA σ)
    (ia : Integrable (ca a σ φ dh) (boxVol μ T R a b))
    (ib : Integrable (cb a ds) (boxVol μ T R a b))
    (ic : Integrable (cc a dxx) (boxVol μ T R a b)) :
    (∫ y, (∫ t, expected P AA μ X a ha σ φ dh ds dxx y.1 y.2 t ∂clockVol T)
      ∂(space R).prod (cut a b)) ≤ 0 := by
  obtain ⟨D,hk,ht,hv,hl⟩ := realized_paths P ha S T
  have g := weak_regular (branchPath S) ht hv
  have m := actual_slices P ha s j₀ w b₀ f hj S pa pj hv ht hab R
  rw [←ht] at test ia ib ic ⊢
  have ig := adj_l1 P ha AA (D:=D) ia ib ic
  rw [← read_adj P ha AA (hv.mono fun _ h => h.1) ig]
  exact box_drift P ha s j₀ w b₀ f hj hab hr test sign hv g m _ hl ia ib ic
