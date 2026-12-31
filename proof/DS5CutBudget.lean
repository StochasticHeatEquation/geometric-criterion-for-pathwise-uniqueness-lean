import DS5PositiveCut

/-! The local pairing only gives an upper bound on the conditional mean.
    A single reverse scalar inequality ON THE CUT suffices. No optional
    sampling at a path-dependent time and no martingale upgrade of LocalOn. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.Group19.Killed (Right)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart DS5.Success
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Cut
set_option maxHeartbeats 1000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R : ℝ}
  {p : Trial P F q H a K A h} {X : Paths.Process Ω} {θ : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E} {N : Ω → E} {μ : State} {u : ℝ≥0} {J : ℕ}

variable [F.IsComplete P] [F.IsRightContinuous]
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ}



def CutBudget (p : Trial P F q H a K A h) : Prop :=
  (∫ ω in p.cut, p.X 2 p.t ω ∂P) ≤ ∫ ω in p.cut, p.mass 2 ω ∂P

def StartReading (p : Trial P F q H a K A h) (δ : Ω → State)
    (W : ℝ≥0 → Ξ → ℝ) (Q : Measure Ξ) (J : ℕ) : Prop :=
  ∀ᵐ w ∂P.restrict p.cut, p.X 2 p.t w =
    ∫ y, survival W Q J ((2-p.t : ℝ≥0) : ℝ) K q y ∂centered p.x (δ w).toMeasure

theorem integrable_at_end (p : Trial P F q H a K A h) : Integrable (p.mass 2) P := by
  have h := int_mass p 2
  change Integrable (p.mass (absTime p 2)) P at h
  rw [last] at h
  exact h

theorem integrable_at_start (p : Trial P F q H a K A h) : Integrable (p.X 2 p.t) P := by
  have h₂ : (2:ℝ≥0) ∈ Icc p.t 2 := ⟨p.time,le_rfl⟩
  have h₁ : p.t ∈ Icc p.t 2 := ⟨le_rfl,p.time⟩
  have hd := int_mass p 0
  change Integrable (p.mass (absTime p 0)) P at hd
  rw [init] at hd
  refine hd.mono' ((p.xm 2 h₂ p.t h₁).mono (F.le p.t) le_rfl).aestronglyMeasurable ?_
  filter_upwards [p.xn 2 h₂,p.bound 2 h₂ p.t h₁] with w hn hb
  rw [Real.norm_eq_abs,abs_of_nonneg (hn p.t h₁)]
  exact hb

theorem initial_upper (p : Trial P F q H a K A h) :
    P[p.mass 2 | F p.t] ≤ᵐ[P] p.X 2 p.t := by
  have h₂ : (2:ℝ≥0) ∈ Icc p.t 2 := ⟨p.time,le_rfl⟩
  have h₁ : p.t ∈ Icc p.t 2 := ⟨le_rfl,p.time⟩
  have hh := FarPair.condLocal le_rfl p.time (p.xm 2 h₂ p.t h₁) (p.loc 2 h₂) (p.xn 2 h₂)
  have he := p.endpoint 2 h₂
  have hi : Integrable (p.X 2 2) P := (integrable_at_end p).congr he.symm
  have hn : 0 ≤ᵐ[P] p.X 2 2 := (p.xn 2 h₂).mono fun ω h => h 2 h₂
  filter_upwards [hh,condLExp_ofReal (F p.t) hi hn,
    condExp_congr_ae (m:=F p.t) he,p.xn 2 h₂] with w hw he' ha hp
  simp only [he',ha] at hw
  exact (ENNReal.ofReal_le_ofReal_iff (hp p.t h₁)).mp hw

theorem initial_iff_budget (p : Trial P F q H a K A h) :
    (P[p.mass 2 | F p.t] =ᵐ[P.restrict p.cut] p.X 2 p.t) ↔ CutBudget p := by
  have hc : Integrable (P[p.mass 2 | F p.t]) P := integrable_condExp
  have hi := integrable_at_start p
  have he := setIntegral_condExp (F.le p.t) (integrable_at_end p) p.mc
  constructor
  · intro h
    unfold CutBudget
    exact ((integral_congr_ae h.symm).trans he).le
  · intro h
    unfold CutBudget at h
    let D := fun w => p.X 2 p.t w - P[p.mass 2 | F p.t] w
    have hp : ∀ᵐ w ∂P.restrict p.cut, 0 ≤ D w :=
      ae_restrict_of_ae ((initial_upper p).mono fun w hw => sub_nonneg.mpr hw)
    have hz : (∫ w in p.cut, D w ∂P) = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hp)
      unfold D
      rw [integral_sub hi.integrableOn hc.integrableOn,he]
      exact sub_nonpos.mpr h
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hp (hi.sub hc).integrableOn).mp hz
    filter_upwards [hzero] with w hw
    exact (sub_eq_zero.mp (show p.X 2 p.t w - P[p.mass 2 | F p.t] w = 0 from hw)).symm

theorem initial_of_budget (h : CutBudget p) (read : StartReading p δ W Q J) :
    InitialMean p δ W Q J := by
  filter_upwards [(initial_iff_budget p).mpr h,read] with w hw hr
  exact hw.trans hr

#print axioms integrable_at_end
#print axioms integrable_at_start
#print axioms initial_upper
#print axioms initial_iff_budget
#print axioms initial_of_budget
end DS5.Cut
