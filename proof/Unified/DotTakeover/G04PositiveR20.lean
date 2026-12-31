import Unified.DotTakeover.G04ActualR19
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open Unified.Theory01.PowerHeat G04.Canonical SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual

/-- The cutoff statement, including the actual stopped identity and
compensator. Constants depend only on the displayed branch index
(and on q for the symbol gap). -/
structure Outcome {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (f : ℝ → ℝ) (μ : FiniteMeasure ℝ) (V : Paths.Process Ω) (v : Paths.Field Ω)
    (η : Ω → WithTop ℝ≥0) (J : Ω → List Hit)
    (α γ : ℝ) (b : Branch) (ε L B : ℝ) (T : ℝ≥0) : Prop where
  raw : Raw P F μ V v η J α γ b ε L B T
  mild : MildAt P μ V v (first η T α v B) J α b ε T
  stop : IsStoppingTime F (first η T α v B)
  clock : (∫ ω, (ClockRoot.accrued α v ω (endTime T (first η T α v B) ω)).toReal ∂P) ≤
      (b.symbol 1 1)⁻¹ * Real.exp L
  exit : P.real {ω | first η T α v B ω ≤ T} ≤
      (∫ y, f y) / L + (b.symbol 1 1)⁻¹ * Real.exp L / B
  alive : ∀ A, MeasurableSet A →
    Integrable (survive V (first η T α v B) T A) P ∧
      (∫ ω, survive V (first η T α v B) T A ω ∂P) ≤ (heat μ T).real A
  gap : ∀ q x : ℝ, b.index < q → q < α → 0 ≤ x →
      0 ≤ x ^ b.index - b.symbol ε x ∧
      x ^ b.index - b.symbol ε x ≤ b.gapConst q * ε ^ (q - b.index) * x ^ q

variable {α γ : ℝ} {f : ℝ → ℝ}

theorem outcome_of_raw {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {V : Paths.Process Ω} {v : Paths.Field Ω}
    {η : Ω → WithTop ℝ≥0} {J : Ω → List Hit} {b : Branch} {ε L B : ℝ} {T : ℝ≥0}
    (x : Raw P F μ V v η J α γ b ε L B T)
    (hm : MildAt P μ V v (first η T α v B) J α b ε T)
    (hf : ∀ y, 0 ≤ f y) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f)
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y))) :
    Outcome P F f μ V v η J α γ b ε L B T := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := x.conclusions hm f hf hs hc hμ
  exact ⟨x,hm,h1,h2,h3,h4,h5⟩

/-- Same probability space, completed history and marked rain for all
cutoffs, levels, budgets and finite horizons. The only input data are
the original exponents and the deterministic nonnegative test function. -/
theorem positive_from_f (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (hj : 1 < α * γ) (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) :
    let j := dualIndex ha hγ hj
    let D := driver ha hγ hj
    let P := sourceLaw j
    let F := sourceFiltration j
    IsProbabilityMeasure P ∧ F.IsComplete P ∧ F.IsRightContinuous ∧
    D.N = rain ∘ points j ∧ j.val = α * γ ∧
    ∃ μ : FiniteMeasure ℝ,
      μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      mass μ = (∫ y, f y) ∧
      ∀ ε : ℝ, 0 < ε ∧ ε ≤ 1 →
      ∃ W : Iterate.Family, GlobalLaw α ((Branch.stable j).drift ε) W ∧
      ∀ (L B : ℝ) (T : ℝ≥0), 1 + (∫ y, f y) < L → 0 < B →
        let b : Iterate.Data := ⟨W,α,ε,L,B,T,μ⟩
        Weights.listed D α ε (b.killed D) (b.stop D) T (b.points D) ∧
        (∀ᵐ ω ∂P, (b.points D ω).Pairwise (fun p q => p.1 < q.1)) ∧
        (∀ᵐ ω ∂P, ∃ n, b.choice D n ω = none) ∧
        Outcome P F f μ (b.path D) (b.killed D) (b.massTime D) (b.jumps D)
          α γ (.stable j) ε L B T := by
  let j := dualIndex ha hγ hj
  let D := driver ha hγ hj
  have hrc : (sourceFiltration j).IsRightContinuous :=
    usual_rc (P:=sourceLaw j) (recorded j)
  have hco : (sourceFiltration j).IsComplete (sourceLaw j) :=
    usual_complete (P:=sourceLaw j) (recorded j)
  obtain ⟨μ,hμ,hm⟩ := Recovery.initial f hf hs hc
  refine ⟨source_prob j,hco,hrc,rfl,rfl,μ,hμ,hm,?_⟩
  intro ε he
  obtain ⟨W,hw⟩ := absorbing_heat_step ha.1 ha.2 ((Branch.stable j).drift_nonneg he.1)
  refine ⟨W,hw,?_⟩
  intro L B T hL hB
  let b : Iterate.Data := ⟨W,α,ε,L,B,T,μ⟩
  have hb : b.good := ⟨zero_lt_one.trans ha.1,he.1,hw.joint⟩
  have hl : 1 + mass μ < L := by rwa [hm]
  obtain ⟨hraw,hmild⟩ := b.actual D ha hγ rfl he hl hB hw
  exact ⟨b.exact_points D hb,(b.list_spec D hb).mono (fun _ h => h.1),b.exits D hb,
    outcome_of_raw hraw hmild hf hs hc hμ⟩

end G04.Dual
