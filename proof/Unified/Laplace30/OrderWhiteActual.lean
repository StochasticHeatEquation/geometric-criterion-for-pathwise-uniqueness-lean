import Unified.Laplace30.G04WhiteA5R2

/-! White-noise correlation on ordinary weak paths via the actual grids,
without assuming a fixed-time density or a Dynkin formula. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
set_option maxHeartbeats 440000
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω} {W : WhiteNoise P F}
    {b : Fixed 2} {μ ν : State} {X Y : Paths.Process Ω} {v w : Paths.Field Ω}

theorem white_read_actual (a : Admissible 2 γ) (ht : 0 < T)
    (p : Physical (.white W) b γ U) :
    WhiteRead W b γ U T :=
  white_read_actual_R2 a ht p

theorem white_continuous_actual (a : Admissible 2 γ)
    (hx : Local16.SchemePath (.white W) b.scheme γ (μ+ν) X v)
    (hy : Local16.SchemePath (.white W) b.scheme γ μ Y w)
    (ht : 0 < T) : ContinuousCorrelation P T ν X Y :=
  white_continuous_original_R2 (b:=b) (W:=W) a ht hx hy

theorem white_borel_actual (a : Admissible 2 γ)
    (hx : Local16.SchemePath (.white W) b.scheme γ (μ+ν) X v)
    (hy : Local16.SchemePath (.white W) b.scheme γ μ Y w)
    (ht : 0 < T) : BorelCorrelation P T ν X Y :=
  by
    intro g mg ng bg ψ mψ nψ bψ dψ
    rw [heat_flip]
    exact white_original_correlation_read_R2 (W:=W) (b:=b) a ht hx hy g mg ng bg ψ mψ nψ bψ dψ

theorem white_laplace_order (a : Admissible 2 γ) (ht : 0 < T)
    (p : Physical (.white W) b γ U) (q : WhiteLocal W b γ T) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ B, ∀ x, f x ≤ B) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ μ ν : State, BorelCorrelation P T ν (U (μ+ν)) (U μ) :=
  p.laplace_actual a ht (white_read_actual a ht p) q trivial

/-- Only the marked case needs a read and finite-sign input. -/
def RemainingPair (T : ℝ≥0) (U : State → Paths.Process Ω) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _,.white _,_,_ => True
  | _,.marked N,b,a => MarkedRows N b a U T ∧ MarkedSign N b a T

def RemainingPass (T : ℝ≥0) (U : State → Paths.Process Ω) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _,.white W,b,_ => WhiteLocal W b γ T
  | _,.marked N,b,a => MarkedRows N b a U T ∧ MarkedLocal N b a T

theorem pass_inputs {d : Driver P F α} {b : Fixed α} (a : Admissible α γ) (ht : 0 < T)
    (p : Physical d b γ U) (r : RemainingPass T U d b a) :
    ReadSource U T d b a ∧ ForwardSource T d b a := by
  cases d with
  | white W => exact ⟨white_read_actual a ht p,r⟩
  | marked N => exact r

def MarkedPairInput (a : Admissible α γ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : Driver P F α} {b : Fixed α} {U : State → Paths.Process Ω},
    Physical d b γ U → ∀ T : ℝ≥0, 0 < T → RemainingPair T U d b a

theorem source_pairs (a : Admissible α γ) (h : MarkedPairInput.{u} a) :
    ContinuousPairs.{u} α γ := by
  apply continuous_pairs_actual a
  intro Ω m P ip F iF jF d b U p T ht
  cases d with
  | white W => exact ⟨white_read_actual a ht p,trivial⟩
  | marked N => exact h p T ht

theorem white_pairs (a : Admissible 2 γ) :
    ContinuousPairs.{u} 2 γ := by
  apply source_pairs a
  intro Ω m P ip F iF jF d b U p T ht
  have eq : ∀ {c : ℝ} (d : Driver P F c) (b : Fixed c) (a : Admissible c γ),
      c = 2 → RemainingPair T U d b a := by
    intro c d b a hc
    cases d with
    | white W => trivial
    | @marked δ N => exact (δ.property.2.ne hc).elim
  exact eq d b a rfl

end Unified.Laplace30.DualOrder
