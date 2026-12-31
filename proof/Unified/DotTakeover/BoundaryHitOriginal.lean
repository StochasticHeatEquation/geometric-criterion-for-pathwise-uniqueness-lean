import Unified.Theory14.WeakBoundaryHitUpper
import Unified.Theory15.WeakPastDetectionRead
import SHEUnified.ZoomHitUpper
import SHEUnified.ZoomAccessEvent

/-! Original boundary-hit. The only spectral input is the exact upper
bound for Q_b V at the original rho, on the original actual law. All
other inputs, including H≤CV, arbitrary stochastic basis, preterminal
event and any continuous terminal density, are supplied by the proved
physical interfaces. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.BoundaryHit
open Unified.Local17.Physical
open Unified.Theory14 (BoundarySolution canonicalBoundary boundaryCost boundaryCost_nonneg)
open Unified.Theory15 (BoundaryPower beforeTerminal beforeTerminal_le)
open Unified.Theory11.SpectralCover (ordered_unit_hit ordered_wide)
universe v
set_option maxHeartbeats 900000

theorem geometry_focus_eq (s k x : ℝ) (μ : FM) :
    CriticalGeometry.focus s k x μ = focus s k x μ := rfl

theorem geometry_wide_eq (μ : FM) :
    CriticalGeometry.wide 128 μ = wide μ := rfl

theorem geometry_Q_eq (K : Law) (k b : ℝ) (φ : FM→ℝ) (μ : FM) :
    CriticalGeometry.unitQ K k b φ μ = Unified.Local17.readQ K focus k b φ μ := rfl

theorem original_hit_domination {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) :
    ∃ D : ℝ, 0<D ∧ ∀ ν, CriticalGeometry.unitHit K ν≤D*CriticalGeometry.wide 128 ν := by
  obtain ⟨D,hD,upper⟩ := SHEUnified.ZoomHits.actual_upper actual
  exact ⟨D,hD,fun ν => by rw [ordered_unit_hit,ordered_wide]; exact (upper ν).1⟩

theorem boundary_power_actual {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {J : Law} {α γ : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (sol : BoundaryPower P F μ X u J α γ) : actualLaw.{v} J α γ := by
  rcases sol with ⟨W,h,rfl,rfl⟩|⟨a,N,h,rfl,rfl⟩
  · exact white_actual_law.{v} h.admissible
  · exact jump_actual_law.{v} (a:=a) h.admissible

/-- At this fixed terminal time the canonical boundary and every a.s.
continuous density representative define the same event modulo P-null
sets. No separate measurability of the chosen density is assumed. -/
theorem boundary_event_version {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {T : ℝ} (f : Ω→ℝ→ℝ≥0)
    (reg : ∀ᵐ w ∂P, Continuous (f w) ∧ (X T.toNNReal w : Measure ℝ)=Paths.densityMeasure (f w))
    (x r : ℝ) :
    P.real (CriticalGeometry.ballHit (fun w => frontier {y | (f w y:ℝ)=0}) x r) =
      P.real (CriticalGeometry.ballHit (canonicalBoundary X T) x r) := by
  have e : CriticalGeometry.ballHit (fun w => frontier {y | (f w y:ℝ)=0}) x r
      =ᵐ[P] CriticalGeometry.ballHit (canonicalBoundary X T) x r := by
    filter_upwards [reg] with w hw
    have h : (⇑(Shift.recoveredProfile (X T.toNNReal w))) = f w :=
      Paths.density_unique (Shift.recoveredProfile _).continuous hw.1
        ((Shift.recover_spec (μ:=X T.toNNReal w) ⟨f w,hw.1,hw.2⟩).symm.trans hw.2)
    change ((frontier {y | (f w y:ℝ)=0}∩Ioo (x-r) (x+r)).Nonempty) ↔
      ((frontier {y | (Shift.recoveredProfile (X T.toNNReal w) y:ℝ)=0}∩Ioo (x-r) (x+r)).Nonempty)
    rw [h]
  unfold Measure.real
  rw [measure_congr e]

/-- Exact paper boundary-hit consequence of the original strict spectral
Q_b V estimate, using the SAME rho. The constant is fixed before all
original stochastic bases, solutions, terminal-density representatives,
centers and radii. The original Q_b H identity is also retained. -/
theorem boundary_hit_original {K : Law} {α γ ρ : ℝ}
    (actual : actualLaw.{0} K α γ)
    (spectral : ∃ A : ℝ, 0≤A ∧ ∀ b∈Ioc (0:ℝ) 1, ∀ ν : FM,
      Unified.Local17.readQ K focus (powerIndex α γ) b wide ν≤A*b^ρ*wide ν) :
    ∀ μ : FM, μ≠0 → ∀ T : ℝ, 0<T →
      ∃ C : ℝ, 0≤C ∧
        ∀ {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
          {J : Law} {X : Paths.Process Ω} {u : Paths.Field Ω},
          BoundaryPower P F μ X u J α γ →
          ∀ (f : Ω→ℝ→ℝ≥0), (∀ᵐ w ∂P, Continuous (f w) ∧
            (X T.toNNReal w : Measure ℝ)=Paths.densityMeasure (f w)) →
          ∀ x r : ℝ, 0<r → r≤Real.sqrt T →
            let E := CriticalGeometry.ballHit (fun w => frontier {y | (f w y:ℝ)=0}) x r
            @NullMeasurableSet Ω (beforeTerminal F T) E (P.trim (beforeTerminal_le F T)) ∧
            P.real E =
              Unified.Local17.readQ K focus (powerIndex α γ) (r^2/T) (CriticalGeometry.unitHit K)
                (focus T (powerIndex α γ) x μ) ∧
            P.real E ≤ C*r^(2*ρ) := by
  obtain ⟨A,hA,main⟩ := spectral
  obtain ⟨D,hD,dom⟩ := original_hit_domination actual
  let k := powerIndex α γ
  have spec : ∀ b : ℝ, 0<b → b≤1 → ∀ ν : FM,
      CriticalGeometry.unitQ K k b (CriticalGeometry.wide 128) ν≤A*b^ρ*CriticalGeometry.wide 128 ν := by
    intro b hb hb' ν
    rw [geometry_Q_eq,geometry_wide_eq]
    exact main b ⟨hb,hb'⟩ ν
  intro μ hm T ht
  refine ⟨boundaryCost μ k T ρ A D,boundaryCost_nonneg μ k ρ ht hA hD.le,?_⟩
  intro Ω m P pp F fc fr J X u sol f reg x r hr hrt E
  have hJ := boundary_power_actual sol
  have eqK : J=K := SHEUnified.ZoomAccess.actual_same hJ actual
  subst J
  have sol' : BoundarySolution P F K α γ μ X u := sol
  have ev := boundary_event_version f reg x r
  refine ⟨Unified.Theory15.preterminal_boundary_hit_completed sol ht f reg (x-r) (x+r),?_,?_⟩
  · change P.real (CriticalGeometry.ballHit (fun w => frontier {y | (f w y:ℝ)=0}) x r) = _
    rw [ev,Unified.Theory14.weak_boundary_hit_scaling sol' hm ht x r hr hrt,
      geometry_Q_eq,geometry_focus_eq]
  · change P.real (CriticalGeometry.ballHit (fun w => frontier {y | (f w y:ℝ)=0}) x r) ≤ _
    rw [ev]
    exact Unified.Theory14.weak_ball_bound sol' hm ht hA hD.le dom spec x r hr hrt

/-- The original probability statement as a proposition. It does not
mention a separately chosen transition, kernel or auxiliary stochastic
hypothesis; every original power solution and every a.s. continuous
terminal density representative is covered. -/
def PaperBoundaryHit (α γ ρ : ℝ) : Prop :=
  ∀ μ : FM, μ≠0 → ∀ T : ℝ, 0<T → ∃ C : ℝ, 0≤C ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      {J : Law} {X : Paths.Process Ω} {u : Paths.Field Ω},
      BoundaryPower P F μ X u J α γ →
      ∀ (f : Ω→ℝ→ℝ≥0), (∀ᵐ w ∂P, Continuous (f w) ∧
        (X T.toNNReal w : Measure ℝ)=Paths.densityMeasure (f w)) →
      ∀ x r : ℝ, 0<r → r≤Real.sqrt T →
        P.real (CriticalGeometry.ballHit (fun w => frontier {y | (f w y:ℝ)=0}) x r) ≤ C*r^(2*ρ)

/-- Exactly the upper spectral clause of the original Proposition
spectral, with its actual-law witness and its original exponent. The
remaining clauses of that proposition are not needed for this lemma. -/
def OriginalSpectralUpper (α γ ρ : ℝ) : Prop :=
  ∃ K : Law, actualLaw.{0} K α γ ∧
    ∃ A : ℝ, 0≤A ∧ ∀ b∈Ioc (0:ℝ) 1, ∀ ν : FM,
      Unified.Local17.readQ K focus (powerIndex α γ) b wide ν≤A*b^ρ*wide ν

theorem boundary_hit_from_original_spectral {α γ ρ : ℝ}
    (spectral : OriginalSpectralUpper α γ ρ) : PaperBoundaryHit.{v} α γ ρ := by
  obtain ⟨K,actual,main⟩ := spectral
  intro μ hm T ht
  obtain ⟨C,hC,h⟩ := boundary_hit_original.{v} actual main μ hm T ht
  refine ⟨C,hC,?_⟩
  intro Ω m P pp F fc fr J X u sol f reg x r hr hrt
  exact (h P F sol f reg x r hr hrt).2.2

/-- The density from the actual solution at positive time is available
unconditionally by the already proved fixed-time existence/regularity.
This version needs no density representative premise at all. -/
theorem boundary_hit_canonical_from_spectral {α γ ρ : ℝ}
    (spectral : OriginalSpectralUpper α γ ρ) :
    ∀ μ : FM, μ≠0 → ∀ T : ℝ, 0<T → ∃ C : ℝ, 0≤C ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
        {J : Law} {X : Paths.Process Ω} {u : Paths.Field Ω},
        BoundaryPower P F μ X u J α γ →
        ∀ x r : ℝ, 0<r → r≤Real.sqrt T →
          P.real (CriticalGeometry.ballHit (canonicalBoundary X T) x r)≤C*r^(2*ρ) := by
  have original := boundary_hit_from_original_spectral.{v} spectral
  intro μ hm T ht
  obtain ⟨C,hC,h⟩ := original μ hm T ht
  refine ⟨C,hC,?_⟩
  intro Ω m P pp F fc fr J X u sol x r hr hrt
  let f : Ω→ℝ→ℝ≥0 := fun w => ⇑(Shift.recoveredProfile (X T.toNNReal w))
  have reg : ∀ᵐ w ∂P, Continuous (f w) ∧
      (X T.toNNReal w : Measure ℝ)=Paths.densityMeasure (f w) :=
    (Unified.Theory15.weak_fixed_density sol ht).mono fun w hw =>
      ⟨(Shift.recoveredProfile _).continuous,hw⟩
  exact h P F sol f reg x r hr hrt

/-- Direct original full Gaussian solution scope, without needing a
conditional density or a separately chosen kernel on the solution basis. -/
theorem white_boundary_hit_from_spectral {γ ρ : ℝ}
    (spectral : OriginalSpectralUpper 2 γ ρ) :
    ∀ μ : FM, μ≠0 → ∀ T : ℝ, 0<T → ∃ C : ℝ, 0≤C ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)
        {X : Paths.Process Ω} {u : Paths.Field Ω}, Gaussian.Solution W γ μ X u →
        ∀ x r : ℝ, 0<r → r≤Real.sqrt T →
          P.real (CriticalGeometry.ballHit (canonicalBoundary X T) x r)≤C*r^(2*ρ) := by
  intro μ hm T ht
  obtain ⟨C,hC,h⟩ := boundary_hit_canonical_from_spectral.{v} spectral μ hm T ht
  refine ⟨C,hC,?_⟩
  intro Ω m P pp F fc fr W X u sol
  have law : BoundaryPower P F μ X u (Shift.whiteKernel.{v} sol.admissible) 2 γ :=
    Or.inl ⟨W,sol.weakSolution,rfl,rfl⟩
  exact h P F law

/-- Direct original full local stable solution scope, with the original
marked PRM and original alpha carried by Stable.Index. -/
theorem marked_boundary_hit_from_spectral (a : Stable.Index) {γ ρ : ℝ}
    (spectral : OriginalSpectralUpper a.val γ ρ) :
    ∀ μ : FM, μ≠0 → ∀ T : ℝ, 0<T → ∃ C : ℝ, 0≤C ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous] (N : Stable.MarkedPRM a P F)
        {X : Paths.Process Ω} {u : Paths.Field Ω}, Stable.LocalSolution N γ μ X u →
        ∀ x r : ℝ, 0<r → r≤Real.sqrt T →
          P.real (CriticalGeometry.ballHit (canonicalBoundary X T) x r)≤C*r^(2*ρ) := by
  intro μ hm T ht
  obtain ⟨C,hC,h⟩ := boundary_hit_canonical_from_spectral.{v} spectral μ hm T ht
  refine ⟨C,hC,?_⟩
  intro Ω m P pp F fc fr N X u sol
  have law : BoundaryPower P F μ X u (Shift.jumpKernel.{v} (b:=a) sol.admissible) a.val γ :=
    Or.inr ⟨a,N,sol.weakSolution,rfl,rfl⟩
  exact h P F law

end Unified.DotTakeover.BoundaryHit
#print axioms Unified.DotTakeover.BoundaryHit.geometry_focus_eq
#print axioms Unified.DotTakeover.BoundaryHit.geometry_wide_eq
#print axioms Unified.DotTakeover.BoundaryHit.geometry_Q_eq
#print axioms Unified.DotTakeover.BoundaryHit.original_hit_domination
#print axioms Unified.DotTakeover.BoundaryHit.boundary_event_version
#print axioms Unified.DotTakeover.BoundaryHit.boundary_hit_original
#print axioms Unified.DotTakeover.BoundaryHit.PaperBoundaryHit
#print axioms Unified.DotTakeover.BoundaryHit.OriginalSpectralUpper
#print axioms Unified.DotTakeover.BoundaryHit.boundary_hit_from_original_spectral
#print axioms Unified.DotTakeover.BoundaryHit.boundary_hit_canonical_from_spectral
#print axioms Unified.DotTakeover.BoundaryHit.white_boundary_hit_from_spectral
#print axioms Unified.DotTakeover.BoundaryHit.marked_boundary_hit_from_spectral

