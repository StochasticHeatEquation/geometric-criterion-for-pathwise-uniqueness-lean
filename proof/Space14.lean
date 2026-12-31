import Diff14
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

def xH (D : PathData Ω) (p : Point Ω) :=
  deriv (fun x => valH P D ha A (p.1,x,p.2.2)) p.2.1

theorem space_at (hz : Good D ρ z) (h x : ℝ) :
    HasDerivAt (fun y => valH P D ha A (z,y,h)) (xH P ha A D (z,x,h)) x ∧
    HasDerivAt (fun y => xH P ha A D (z,y,h)) (xxH P D ha A ρ (z,x,h)) x := by
  by_cases ne : D.m z = 0
  · have null (y : ℝ) : ((win P D ha).now (z,y,h)).z = 0 := by
      change (∫ w, P.weight (posH a h) y w ∂D.m z) = 0
      simp [ne]
    simp only [xH,valH,xxH,null,(P.zero A (0 : Measure ℝ)).2.2,ite_true,deriv_const']
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  let r := fun y => P.q1 (ρ z) y (posH a h)
  have hp (y : ℝ) : 0 < r y := pos_q P hz ne (posH_pos ha h) y
  have d := P.differentiate (posH_pos ha h) hz.2 x
  have hf (y : ℝ) := (P.H_diff A.hF (hp y)).comp y (d.space y).differentiableAt.hasDerivAt
  have e : deriv (fun y => P.H A.F (r y)) = (P.sharp A.F ∘ r) * deriv r :=
    funext fun y => (hf y).deriv
  have hd : DifferentiableAt ℝ (deriv (fun y => P.H A.F (r y))) x := by
    rw [e]
    exact (((P.sharp_diff A.hF (hp x)).comp x (d.space x)).mul d.space2).differentiableAt
  simp only [xH,valH,xxH,obs_q P ha hz]
  rw [if_neg (hp x).ne']
  exact ⟨(hf x).differentiableAt.hasDerivAt,hd.hasDerivAt⟩
