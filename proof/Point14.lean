import Right14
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

def RegularNow (D : PathData Ω) (ρ : ℝ × Ω → ℝ → ℝ) (z : ℝ × Ω) :=
  D.m z = ac (ρ z) ∧ Measurable (ρ z) ∧ (∀ y, 0 ≤ ρ z y) ∧
  Integrable (ρ z) ∧ Integrable (fun y => ρ z y ^ 2)

theorem RegularNow.good (h : RegularNow D ρ z) : Good D ρ z :=
  ⟨h.1,h.2.2.2.1⟩

theorem three_sign (σ : ℝ) (sign : P.ShapeSign AA σ)
    (φ : Test) (pos : ∀ t x h, 0 ≤ φ t x h)
    (i : ℕ) (p : Point Ω) (rp : RegularNow D ρ p.1) :
    hv P D ha AA ρ i σ φ p + tv P D ha AA ρ i φ p + xv P D ha AA ρ i φ p ≤ 0 := by
  have hp : 0 < atH a p := posH_pos ha _
  have hg : 0 ≤ ((win P D ha).active i).indicator (lift φ) p := by
    rw [event]
    split
    · exact pos _ _ _
    · exact le_rfl
  unfold hv tv xv
  rw [← mul_add,← mul_add]
  refine mul_nonpos_of_nonneg_of_nonpos hg ?_
  by_cases hz : ((win P D ha).now p).z = 0
  · simp [hPsi,valPsi,generator,xxH,hz,psi]
  have hpz : 0 < P.q1 (ρ p.1) p.2.1 (atH a p) := by
    change 0 < P.q1 (ρ p.1) p.2.1 (posH a p.2.2)
    rw [← show ((win P D ha).now p).z = _ from obs_q P ha rp.good p.2.1 p.2.2]
    exact lt_of_le_of_ne ((win P D ha).now p).nz (Ne.symm hz)
  have hv' : valPsi P D ha AA p = P.Psi AA (ρ p.1) p.2.1 (atH a p) := by
    change P.psi AA (P.stateAt (D.m p.1) _ _ hp).z (P.stateAt (D.m p.1) _ _ hp).n = _
    rw [rp.1,P.state_ac _ _ _ hp hpz]; rfl
  simp only [hPsi,generator,xxH,if_neg hz,hv',neg_div,neg_mul,← sub_eq_add_neg]
  obtain ⟨_,hr,hp',hi,hi'⟩ := rp
  simpa only [pointDrift,neg_mul] using P.regular_sign s j₀ w b₀ f hj σ sign hp hr hp' hi hi' hpz
