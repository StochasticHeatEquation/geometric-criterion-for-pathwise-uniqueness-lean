import Bounds14
open scoped ContDiff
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

variable {b δ L : ℝ} (hl : 0 ≤ L)
local notation "Π₁" => Panel P a b δ L
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

variable (hd : 0 < δ)
include ha hl hd
theorem derivative_est :
    UB (fun v : Π₁ => deriv (P.Psi A v.r v.x) v.h) ∧
    UB (fun v : Π₁ => deriv (deriv (fun y => P.H A.F (P.q1 v.r y v.h))) v.x) := by
  have hc := P.cp
  have hp (v : Π₁) := ha.trans_le v.inside.1
  have hz (v : Π₁) : 0 < P.q1 v.r v.x v.h := hd.trans_le v.lower
  have lo (v : Π₁) : δ ≤ P.q1 v.r v.x v.h := v.lower
  have h (v : Π₁) : a ≤ v.h := v.inside.1
  have hs (v : Π₁) : √(P.c*a) ≤ √(P.c*v.h) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h v) hc.le)
  obtain ⟨u,w,i,m,t⟩ := single_est P ha (b:=b) (δ:=δ) hl
  obtain ⟨j,k,g⟩ := double_est P ha (b:=b) (δ:=δ) hl
  have heat₁ := (((UB.c (-P.k-1/2)).mul u).add (m.dt (2*P.c))).div ha h
  have heat₂ := (((UB.c (-P.k-1/2)).mul w).add (((UB.c (1+P.c)).mul t).dt (2*P.c))).div ha h
  have heat₃ := ((((UB.c (-2*P.k-1)).mul j).add (k.dt (2*P.c))).add (g.dt 2)).div ha h
  have ratio := j.div (pow_pos hd 2)
    (v:=fun v : Π₁ => (P.q1 v.r v.x v.h)^2) (fun v => pow_le_pow_left₀ hd.le (lo v) 2)
  have sh {f : ℝ → ℝ} (hh : ContDiff ℝ ∞ f) := UB.sharp P hz hh
  have d := UB.c (I:=Π₁) P.d
  have grad : UB (fun v : Π₁ => P.gradient A (P.q1 v.r v.x v.h)
      (P.q2 v.r v.x v.h / P.q1 v.r v.x v.h)
      (P.q3 v.r v.x v.h / P.q1 v.r v.x v.h ^ 2)) := by
    exact (((sh A.s).add (d.mul (sh (Ds A.s)))).add
      (ratio.mul ((d.mul (sh (Ds A.j))).sub (sh A.j)))).add
        (((w.div hd lo).mul d).mul (sh (Ds A.w)))
  constructor
  · apply (((heat₁.mul grad).add (heat₂.mul (sh A.w))).add
      (heat₃.mul ((sh A.j).div hd lo))).agree
    intro v
    have f := P.differentiate (hp v) v.hi v.x
    rw [P.psi_scale A (hp v) v.hi (hz v)]
    exact (P.path A f.heat1 f.heat2 f.heat3 (hz v)).deriv
  · have space := i.div (Real.sqrt_pos.2 (mul_pos hc ha)) hs
    have lap := ((m.dt P.c).sub u).div ha h
    apply ((((d.div hd lo).mul (sh (Ds A.hF))).mul space.sq).add
      ((sh A.hF).mul lap)).agree
    intro v
    have f := P.differentiate (hp v) v.hi v.x
    exact P.spatial A (f.space v.x) (Eventually.of_forall fun y =>
      (f.space y).differentiableAt) f.space2 (hz v)
