import Unified.DotTakeover.G04LinearR21
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open Unified.Theory01.PowerHeat G04.Canonical SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual

/-- Heat semigroup on the original deterministic function, including
time zero. -/
def heatOn (f : ℝ → ℝ) (T : ℝ≥0) (x : ℝ) : ℝ :=
  if T = 0 then f x else ∫ y, SheTheorem.heatKernel T (x-y) * f y

theorem heat_eq {μ : FiniteMeasure ℝ} {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y))) (T : ℝ≥0) :
    heat μ T = volume.withDensity (fun x => ENNReal.ofReal (heatOn f T x)) := by
  by_cases ht : T = 0
  · simp [heat,heatOn,ht,hμ]
  rw [heat,ite_eq_right ht]
  apply congrArg (volume.withDensity)
  funext x
  rw [heatOn,ite_eq_right ht,HeatStart.evolve,hμ,
    integral_withDensity_eq_integral_toReal_smul hs.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,ENNReal.toReal_ofReal (hf y),mul_comm]

section
variable {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m)

def Driving : Branch → Type
  | .linear => Unit
  | .stable j => MarkedPRM j P F

/-- The driving object, not a path law, is fixed first. In the
positive branch this identifies every observation with the actual
recursion and every mark with the accepted points of that same source. -/
def EvolutionOn (μ : FiniteMeasure ℝ) (W : Iterate.Family) (α ε L B : ℝ) (T : ℝ≥0)
    (V : Paths.Process Ω) (v : Paths.Field Ω) (η : Ω → WithTop ℝ≥0) (J : Ω → List Hit) :
    (b : Branch) → Driving P F b → Prop
  | .linear, _ => V = (fun t _ => ArcTest.flow W μ t) ∧
       v = (fun t _ y => if t ≤ NoJump.edge W μ α B T then (W μ t y).toNNReal else 0) ∧
       η = (fun _ => ⊤) ∧ J = (fun _ => [])
  | .stable j, D =>
       let d : MarkedPRM j P F := D
       let a : Iterate.Data := ⟨W,α,ε,L,B,T,μ⟩
       V = a.path d ∧ v = a.killed d ∧ η = a.massTime d ∧ J = a.jumps d ∧
       Weights.listed d α ε v (first η T α v B) T (a.points d) ∧
       (∀ᵐ ω ∂P, (a.points d ω).Pairwise (fun p q => p.1 < q.1)) ∧
       (∀ᵐ ω ∂P, ∃ n, a.choice d n ω = none)

end

/-- V8 cutoff-dual-clock, both branches. One complete filtered model,
one driver and one deterministic initial measure for all cutoffs and
finite horizons. In the linear branch ε is an unused dummy parameter,
and ε=1 always suffices. -/
theorem cutoff_dual_clock {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) :
    ∃ (b : Branch), b.index = α * γ ∧ 0 < b.symbol 1 1 ∧
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m), F.IsComplete P ∧ F.IsRightContinuous ∧
    ∃ (D : Driving P F b) (μ : FiniteMeasure ℝ),
      μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      mass μ = (∫ y, f y) ∧
      (∀ T : ℝ≥0, heat μ T = volume.withDensity (fun x => ENNReal.ofReal (heatOn f T x))) ∧
      ∀ ε : ℝ, 0 < ε ∧ ε ≤ 1 →
      ∃ W : Iterate.Family, GlobalLaw α (b.drift ε) W ∧
      ∀ (L B : ℝ) (T : ℝ≥0), 1 + (∫ y, f y) < L → 0 < B →
      ∃ (V : Paths.Process Ω) (v : Paths.Field Ω) (η : Ω → WithTop ℝ≥0) (J : Ω → List Hit),
        EvolutionOn P F μ W α ε L B T V v η J b D ∧
        Outcome P F f μ V v η J α γ b ε L B T := by
  have hj : 1 ≤ α * γ := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans ha.1)).mp hγ.1
  rcases eq_or_lt_of_le hj with h|h
  · obtain ⟨hP,hco,hrc,μ,hμ,hm,W,hw,hu⟩ := linear_from_f ha hγ h.symm f hf hs hc
    refine ⟨.linear,h,Branch.linear.floor_pos,Unit,inferInstance,NoJump.P,hP,NoJump.F,hco,hrc,
      (),μ,hμ,hm,heat_eq hf hs hμ,fun ε he => ⟨W,hw,?_⟩⟩
    intro L B T hL hB
    exact ⟨NoJump.V W μ,NoJump.density W μ α B T,fun _ => ⊤,fun _ => [],
      ⟨rfl,rfl,rfl,rfl⟩,hu ε L B T he hL hB⟩
  let j := dualIndex ha hγ h
  let D := driver ha hγ h
  obtain ⟨hP,hco,hrc,_,_,μ,hμ,hm,hu⟩ := positive_from_f ha hγ h f hf hs hc
  refine ⟨.stable j,rfl,(Branch.stable j).floor_pos,Source j,inferInstance,sourceLaw j,hP,
    sourceFiltration j,hco,hrc,D,μ,hμ,hm,heat_eq hf hs hμ,?_⟩
  intro ε he
  obtain ⟨W,hw,hw'⟩ := hu ε he
  refine ⟨W,hw,?_⟩
  intro L B T hL hB
  let a : Iterate.Data := ⟨W,α,ε,L,B,T,μ⟩
  obtain ⟨hl,ho,hf',hh⟩ := hw' L B T hL hB
  exact ⟨a.path D,a.killed D,a.massTime D,a.jumps D,⟨rfl,rfl,rfl,rfl,hl,ho,hf'⟩,hh⟩

end G04.Dual
