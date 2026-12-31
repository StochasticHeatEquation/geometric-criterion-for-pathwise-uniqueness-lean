import Unified.Local17.ActualHeat
import Unified.Local17.UnitSpectral

/-! The existence quantifiers are those of StateTransition at 24c8b2aa.
Only nonzero starts require a solution. The zero trajectory lives on
an already witnessed space and its kernel is the very same kernel. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v

def whiteExistence (γ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 →
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (W : WhiteNoise Q G) (Y : Paths.Process S) (u : Paths.Field S),
      Gaussian.Solution W γ μ Y u

def jumpExistence (a : Stable.Index) (γ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 →
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (D : Stable.MarkedPRM a Q G) (Y : Paths.Process S) (u : Paths.Field S),
      Stable.LocalSolution D γ μ Y u

def actualLaw (K : Law) (α γ : ℝ) : Prop :=
  (∃ hg : 1/2 ≤ γ ∧ γ < 1, α = 2 ∧ K = Shift.whiteKernel.{v} hg ∧ whiteExistence.{v} γ) ∨
  (∃ (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1),
    α = a.val ∧ K = Shift.jumpKernel.{v} (b:=a) hg ∧ jumpExistence.{v} a γ)

variable {K : Law} {α γ : ℝ}

theorem zero_start (hz : ∀ t, K t 0 = Measure.dirac 0) {μ : FM}
    (h : atStart.{v} K α μ) : atStart.{v} K α 0 := by
  obtain ⟨Ω,m,P,F,X,u,pr,_⟩ := h
  obtain ⟨p,r⟩ := Absorb.emptyPaths P F α
  refine ⟨Ω,m,P,F,0,0,pr,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity,r⟩,
    fun t => ?_,?_⟩
  · change P.map (fun _ => (0:FM)) = _
    rw [hz,Measure.map_const,measure_univ,one_smul]
  · intro a d s x _ _ _
    have e (t : ℝ) : HeatStart.evolve 0 t x = 0 := by
      change (∫ y, heatKernel t (x-y) ∂(0:Measure ℝ)) = 0
      rw [integral_zero_measure]
    simp [e]

theorem actual_states (actual : actualLaw.{v} K α γ) :
    (∀ μ, atStart.{v} K α μ) ∧ (∀ μ, unitState K μ) ∧ ∀ t, K t 0 = Measure.dirac 0 := by
  have h (μ : State) :
      atStart.{v} K α μ.val ∧ unitState K μ.val ∧ ∀ t, K t 0 = Measure.dirac 0 := by
    rcases actual with ⟨hg,rfl,rfl,ex⟩ | ⟨a,hg,rfl,rfl,ex⟩
    · obtain ⟨Ω,m,P,pr,F,ir,ic,W,X,u,sol⟩ := ex μ.val μ.property
      exact white_actual sol
    · obtain ⟨Ω,m,P,pr,F,ir,ic,D,X,u,sol⟩ := ex μ.val μ.property
      exact jump_actual sol
  obtain ⟨ν⟩ := inhabited_state
  have hz := (h ν).2.2
  refine ⟨fun μ => ?_,fun μ => ?_,hz⟩
  · by_cases e : μ = 0
    · rw [e]
      exact zero_start hz (h ν).1
    exact (h ⟨μ,e⟩).1
  · by_cases e : μ = 0
    · rw [e]
      exact absorbing_unit hz
    exact (h ⟨μ,e⟩).2.1

def powerIndex (α γ : ℝ) := (3 - α) / (2 * (α - α * γ))

theorem power_half (actual : actualLaw.{v} K α γ) : 1/2 ≤ powerIndex α γ := by
  have h : 1 < α ∧ α ≤ 2 ∧ 1/α ≤ γ ∧ γ < 1 := by
    rcases actual with ⟨hg,rfl,_⟩ | ⟨a,hg,rfl,_⟩
    · exact ⟨by norm_num,le_rfl,hg⟩
    · exact ⟨a.property.1,a.property.2.le,hg⟩
  obtain ⟨ha,ha',hg,g⟩ := h
  have p := zero_lt_one.trans ha
  have b := (div_le_iff₀ p).mp hg
  have d : 0 < α - α*γ := by nlinarith
  exact (le_div_iff₀ (by positivity : 0 < 2*(α-α*γ))).mpr (by nlinarith)

end Unified.Local17.Physical

#check Unified.Local17.Physical.whiteExistence
#print axioms Unified.Local17.Physical.whiteExistence
#check Unified.Local17.Physical.jumpExistence
#print axioms Unified.Local17.Physical.jumpExistence
#check Unified.Local17.Physical.actualLaw
#print axioms Unified.Local17.Physical.actualLaw
#check Unified.Local17.Physical.zero_start
#print axioms Unified.Local17.Physical.zero_start
#check Unified.Local17.Physical.actual_states
#print axioms Unified.Local17.Physical.actual_states
#check Unified.Local17.Physical.powerIndex
#print axioms Unified.Local17.Physical.powerIndex
#check Unified.Local17.Physical.power_half
#print axioms Unified.Local17.Physical.power_half
