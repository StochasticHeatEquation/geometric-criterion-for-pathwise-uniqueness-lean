import DotL11Difference
import DotL11Charge

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


variable {s t : ℝ≥0}

/-- B allocates the finite variation between the two terms. The sum of
both charges is exactly the original stopped drift on this interval. -/
def LinearError (p : ℕ → TimeGrid s t) (x : ℝ≥0 → Ω → ℝ)
    (B L : ℕ → Ω → ℝ) : Prop :=
  TendstoInMeasure P (fun j ω => linearPart (p j) x ω - B j ω - L j ω) atTop 0

def ConvexError (p : ℕ → TimeGrid s t) (x : ℝ≥0 → Ω → ℝ)
    (d : Ω → ℝ) (B N : ℕ → Ω → ℝ) : Prop :=
  TendstoInMeasure P (fun j ω => nonlinearPart (p j) x ω - (d ω - B j ω) - N j ω) atTop 0

def totalCharge (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω)
    (a : Paths.Field Ω) (n : ℕ) (s t : ℝ≥0) (ω : Ω) :=
  charge r γ K e R δ T X a n t ω - charge r γ K e R δ T X a n s ω

def StepErrors (P : Measure Ω) (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (X : Paths.Process Ω) (a : Paths.Field Ω) (n : ℕ) (s t : ℝ≥0)
    (p : ℕ → TimeGrid s t) (B L N : ℕ → Ω → ℝ) : Prop :=
  LinearError (P:=P) p (level K e R δ T X a n) B L ∧
  ConvexError (P:=P) p (level K e R δ T X a n)
    (totalCharge r γ K e R δ T X a n s t) B N

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem steps_probability (hst : s ≤ t) (ht : t ≤ T)
    {n : ℕ} {p : ℕ → TimeGrid s t} {B L N : ℕ → Ω → ℝ}
    (h : StepErrors P r γ K e R δ T X a n s t p B L N) :
    TendstoInMeasure P (fun j ω => L j ω + N j ω) atTop
      (fun ω => centered r γ K e R δ T μ X a n t ω - centered r γ K e R δ T μ X a n s ω) := by
  refine split_probability h.1 h.2 ?_
  intro j ω
  rw [actual_split (p j) hst ht,totalCharge]
  ring

def StepWitness (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω)
    (a : Paths.Field Ω) (n : ℕ) (s t : ℝ≥0) : Prop :=
  ∃ (p : ℕ → TimeGrid s t) (B L N : ℕ → Ω → ℝ),
    (∀ j, Increment F P s t (fun ω => L j ω + N j ω)) ∧
    UniformIntegrable (fun j ω => L j ω + N j ω) 1 P ∧
    StepErrors P r γ K e R δ T X a n s t p B L N

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem from_steps (hst : s ≤ t) (ht : t ≤ T) {n : ℕ}
    (h : StepWitness P F r γ K e R δ T X a n s t) :
    ClosedIncrement F P s t
      (fun ω => centered r γ K e R δ T μ X a n t ω - centered r γ K e R δ T μ X a n s ω) := by
  obtain ⟨p,B,L,N,hm,hu,h⟩ := h
  exact closed_probability hm hu (steps_probability hst ht h)

theorem raw_steps (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (steps : ∀ n : ℕ, IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0)) →
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T → StepWitness P F r γ K e R δ T X a n s t) :
    RawStops r γ K e R δ T P μ X a :=
  raw_graph ok sol hk he hd fun n hn _ _ hst ht => from_steps hst ht (steps n hn _ _ hst ht)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
