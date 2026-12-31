import TriHeatMain

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

/-- Literal positive-integer numbering of the paper. The extra zeroth value
duplicates the first field and is not used in any coefficient. -/
def numbered (V : ℕ → Paths.Field Ω) (k : ℕ) : Paths.Field Ω := V (k-1)

omit m in
theorem numbered_succ (V : ℕ → Paths.Field Ω) (i : ℕ) :
    numbered V (i+1) = V i := rfl

def g (a γ : ℝ) (k : ℕ) (y u z : ℝ) : ℝ :=
  let j := a * γ
  let l := min (max u 0) (k:ℝ)
  let d := min (max z 0) (k:ℝ)
  if |y| ≤ (k:ℝ) then
    ((l+d)^j-l^j+1/(k:ℝ))^(1/a) - (1/(k:ℝ))^(1/a)
  else 0

theorem amp_g (h : RootAux.Admissible a γ) (k : ℕ) (u v : Paths.Field Ω)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (amp h k u v t ω y : ℝ) = g a γ k y (u t ω y) (v t ω y) := by
  unfold amp
  rw [Range.stage_eq]
  simp only [g,Range.actual,one_div,constants,params]

theorem integral_g (h : RootAux.Admissible a γ) (k T : ℕ) (u v : Paths.Field Ω) :
    Conv.integrand T 1 (amp h k u v) = fun t ω y =>
      g a γ k y (u t ω y) (v t ω y) • Conv.atom T t y := by
  funext t ω y
  simp only [Conv.integrand,Real.rpow_one,amp_g]

/-- All positive indices, all integer strips (including the empty strip),
the strong consistent path selector, and tightness of its actual laws.
Paths.Field takes values in the nonnegative reals. -/
structure Paper (b : Driver P F a) (γ : ℝ) (ν : FiniteMeasure ℝ)
    (u : Paths.Field Ω) (v : ℕ → Paths.Field Ω) : Prop where
  nonneg : ∀ k t ω y, 0 ≤ (v k t ω y : ℝ)
  predictable : ∀ k, 0 < k → Paths.PredictableField F.predictable (v k)
  equation : ∀ k, 0 < k → ∀ T : ℕ, ∃ N : ℝ≥0 → Ω → Conv.Space,
    b.Integral Conv.basis T
      (fun s ω y => g a γ k y (u s ω y) (v k s ω y) • Conv.atom T s y) N ∧
    ∀ᵐ ω ∂P, realField (v k) ω =ᵐ[Clock.spaceTime T] ⇑(Conv.init T ν + N T ω)
  mean : ∀ k, 0 < k → ∀ T : ℕ, ∀ᵐ z ∂Clock.spaceTime T,
    Integrable (fun ω => realField (v k) ω z) P ∧
    (∫ ω, realField (v k) ω z ∂P) = HeatStart.evolve ν z.1 z.2
  selector : ∀ k, 0 < k → Measurable (path (v k)) ∧
    represents P SHEClosed.Actual.PathSpace.read (path (v k)) (v k)
  tight : IsTightMeasureSet (range fun k : ℕ => P.map (path (v k)))

theorem Approx.paper (q : Approx b h ν u V) (c : Conclusion P ν V) :
    Paper b γ ν u (numbered V) := by
  refine ⟨fun _ _ _ _ => NNReal.coe_nonneg _,?_,?_,?_,?_,?_⟩
  · rintro (_|i) hk
    · exact (lt_irrefl _ hk).elim
    exact (q i).predictable
  · rintro (_|i) hk T
    · exact (lt_irrefl _ hk).elim
    obtain ⟨N,hN⟩ := (q i).solves T
    refine ⟨N,?_,hN.mild⟩
    rw [← integral_g h]
    exact hN.stochastic
  · exact fun k _ => c.mean (k-1)
  · exact fun k _ => ⟨c.measurable (k-1),c.paths (k-1)⟩
  · have he : (range fun k : ℕ => P.map (path (numbered V k))) =
        range (fun i : ℕ => P.map (path (V i))) := by
      ext x
      constructor
      · rintro ⟨k,rfl⟩
        exact ⟨k-1,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨i+1,rfl⟩
    rw [he]
    exact c.laws


end SHEUnified.TriHeat
end
