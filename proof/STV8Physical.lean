import STV8Wiener
/-! Consume just the conditional survival identity supplied by the
source-free killed construction on the shifted filtration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type}
    {α γ ξ x : ℝ} {U : Set ℝ}
open SHEUnified.PairFive.Restart
open Group17.StableArray (futureArray)
variable {A : Set Ω} {t : ℝ≥0} {X : Paths.Process Ω} {θ η : Ω → Ω} {N : Ω → E}
    {μ : State} {p : Paths.Field Ω}
open SHEUnified.PairFive.Repair
variable {J : ℕ} {q H c C K k R d : ℝ} {u : ℝ≥0}
variable {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {a : ℝ} {p' : Trial P F q H a K C (s J)}
    {δ : Ω → State} {ζ : ℝ≥0 → Ω → State}

theorem on_cut_of_mass (hJ : 1 ≤ J) (hj : s J ≤ 1/4) (h : DyadicSchedule p')
    {ν : Ω → State} {M : ℝ≥0 → Ω → ℝ}
    (seed : ∀ᵐ w ∂P.restrict p'.cut,
      (ν w).toMeasure.restrict (p'.J p'.t) = (δ w).toMeasure.restrict (p'.J p'.t))
    (identify : M (2-p'.t) =ᵐ[P] p'.mass 2)
    (mean : P[M (2-p'.t) | post F p'.t 0] =ᵐ[P] fun w =>
      ∫ y, Wiener.real {z : PathR | ∀ r ≤ 2-p'.t, (r,y+z r) ∈ elapsedDomain p'}
        ∂(ν w).toMeasure) :
    DS5.Cut.InitialMean p' δ coord Wiener J := by
  rw [cut_clock,zero_add] at mean
  exact initial_of_wiener hJ hj h seed (ae_restrict_of_ae
    ((condExp_congr_ae (m:=F p'.t) identify.symm).trans mean))

open DS5.Gate09 DS5.Grid Unified.Couple Unified.Stable Unified.DotTakeover.Zoom
variable {base : Trial P F q H a K C (s J)} {b p₀ d₀ B : ℝ}
    {D : ClockRoot.Driver P F α}

/-- Choose the physical gate before choosing the signed trials. The
terminal time is the exact cut duration, and the Brownian space here
is the canonical continuous-path space. -/
theorem choose_from_wiener (hit : Ticket base X θ δ D k d₀ B p₀)
    (hJ : 1 ≤ J) (hj : s J ≤ 1/4) (b : ℝ) :
    ∃ S : Set Ω, MeasurableSet[F base.t] S ∧
      (∀ᵐ z ∂P, z ∈ S → z ∈ selected base X θ δ D k d₀ B ∧ θ z ≠ z) ∧
      (∀ᵐ z ∂P, 0 < base.w z → p₀ ≤ P[flag S | F (base.t-(s J).toNNReal)] z) ∧
      ∀ (r n : Trial P F q H a K C (s J)) (fut : ℝ≥0 → Ω → E) (η : Ω → Ω),
        r.t = base.t → r.x = base.x → r.w =ᵐ[P] base.w → (∀ᵐ z ∂P, z ∈ r.cut ↔ z ∈ S) →
        EditsAt r n X fut θ η δ b → DyadicSchedule r →
        ∀ (ν : Ω → State) (M : ℝ≥0 → Ω → ℝ),
        (∀ᵐ w ∂P.restrict r.cut,
          (ν w).toMeasure.restrict (r.J r.t) = (δ w).toMeasure.restrict (r.J r.t)) →
        M (2-r.t) =ᵐ[P] r.mass 2 →
        (P[M (2-r.t) | post F r.t 0] =ᵐ[P] fun w =>
          ∫ y, Wiener.real {z : PathR | ∀ u ≤ 2-r.t, (u,y+z u) ∈ elapsedDomain r}
            ∂(ν w).toMeasure) →
        Before.{v,0} r n X θ fut k b p₀ J := by
  obtain ⟨S,ms,sel,gate,applyCut⟩ := choose_before.{v,0} (E:=E) (b:=b) hit
  refine ⟨S,ms,sel,gate,?_⟩
  intro r n fut η et ex ew ec edits sched ν M seed identify mean
  exact applyCut r n fut η J et ex ew ec edits
    ⟨PathR,inferInstance,Wiener,inferInstance,coord,Wiener_brownian,
      on_cut_of_mass hJ hj sched seed identify mean⟩

end DS5.Success.V8
#print axioms DS5.Success.V8.on_cut_of_mass
#print axioms DS5.Success.V8.choose_from_wiener
