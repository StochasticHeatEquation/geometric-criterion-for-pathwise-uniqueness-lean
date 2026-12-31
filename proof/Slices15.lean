import Noise15
import WeakDensity15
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

variable (S : PowerData μ F γ ν X u) (pa : P.α = alpha S) (pj : P.j = alpha S*γ)
  (ver : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a (alpha S*γ) T o)

include pa pj ha in
theorem stopped_Ls (hh : a ≤ h) (x : ℝ) (i : ℕ) (T : ℝ≥0) :
    let κ := stopped μ (shapeStop X u a (alpha S*γ) (i+1) T T)
    ∀ᵐ v ∂κ, Measurable (leftField u v) → 0 < P.q1 (leftField u v) x h →
      certificateTemporalGenerator S P.x₀ P.β P.c h P.k x s j₀ w b₀ v =
      P.Ls AA (leftField u v) x h := by
  intro κ
  have heat := temporal_heat P ha S hh x i T
  have noise := temporal_noise P ha s j₀ w b₀ f hj S pa pj hh x i T
  have pre := pre_left (branchPath S) (shapeStop X u a (alpha S*γ) (i+1) T T)
  filter_upwards [heat s 0,heat j₀ 2,heat w 1,heat b₀ 3,noise,pre] with v e₁ e₂ e₃ e₄ ne pr
  intro m pos
  rw [ne,Ls,P.physical_densityHeat_Bsharp_C s j₀ w b₀ f hj h x (leftField u v) X u v
    (ha.trans_le hh) m (fun y => (u _ _ y).2) rfl pr pos,heat_sum,e₁,e₂,e₃,e₄]

include pa pj ver in
theorem actual_slices (ht : D.T = T) (hab : a ≤ b) (R : ℝ) (i : ℕ) :
    TSlice P μ D a ha AA u R b i := by
  have law := ver.mono fun _ h => h.2
  have good := weak_regular (branchPath S) ht ver
  obtain ⟨δ,U,hδ,hbd⟩ := pre_bounds P ha hab R ver i
  have m : ∀ᵐ y ∂(space R).prod (cut a b), y.1 ∈ Ioc (-R) R :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have n : ∀ᵐ y ∂(space R).prod (cut a b), y.2 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [m,n] with y hx hh
  have face := unified_certificate_mean P S law ha i hh.1.le y.1 s j₀ w b₀ f hj
  have hact := weak_active (branchPath S) law ha (branch_clock_nonneg S) i
    (stopped_Ls P ha s j₀ w b₀ f hj S pa pj hh.1.le y.1 i T)
  have e : posH a y.2 = y.2 := if_pos (ha.trans hh.1)
  apply Mean.transfer face
  · filter_upwards [ver] with o ho
    intro t
    unfold rawTest
    rw [ho.1 t]
    dsimp only
    have eq : P.stateAt (X t.toNNReal o) (posH a y.2) y.1 (posH_pos ha y.2) =
        P.stateAt (X t.toNNReal o) y.2 y.1 (ha.trans_le hh.1.le) := by
      simp only [stateAt,e]
    rw [eq]
  · filter_upwards [hact,hbd,good] with z hz hb hg
    intro act
    have hpos := hδ.trans_le (((hb act).2 y.2 ⟨hh.1.le,hh.2⟩ y.1
      (abs_le.mpr ⟨hx.1.le,hx.2⟩)).1)
    have gp : Good D (field u) z := ⟨hg.1,hg.2.2.2.1⟩
    rw [generator,if_neg hpos.ne']
    rw [obs_q P ha gp,e] at hpos
    change _ = P.Ls AA (field u z) y.1 (posH a y.2)
    rw [e]
    exact hz act hg.2.1 hpos
