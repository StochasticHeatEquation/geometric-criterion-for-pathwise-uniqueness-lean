import Unified.DotTakeover.Zoom18.OrdinaryImports
import Unified.DotTakeover.Survival.G19DifferenceOriginal
import Unified.Theory15.WeakPastDetectionApplied

/-! The actual interval bound on the original difference is supplied by
Group19. The remaining hypothesis is only existence of a split with the
specified increment equation. It is needed only when both additions and
lower starts are nonzero. No quantitative estimate is an input here. -/
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15 SHEUnified.Group19
universe v
variable {i : Option Stable.Index} {γ b : ℝ}

def boundaryIncrementPairs (i : Option Stable.Index) (γ : ℝ) : Prop :=
  ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (X U Z : Paths.Process Ω),
      orderedWeak i γ P F (ν+δ) X ∧ orderedWeak i γ P F ν U ∧
      (∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w) ∧
      OriginalGap P F δ Z (orderedAlpha i) γ

theorem boundary_ordered_as_power {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {δ : FM} {X : Paths.Process Ω}
    (h : orderedWeak i γ P F δ X) : GivenPower P F δ X (orderedAlpha i) γ := by
  cases i with
  | none => exact Or.inl ⟨rfl,h⟩
  | some a => exact Or.inr ⟨a,rfl,h⟩

theorem boundary_ordered_alpha_range (i : Option Stable.Index) :
    1 < orderedAlpha i ∧ orderedAlpha i ≤ 2 := by
  cases i with
  | none => norm_num [orderedAlpha]
  | some a => exact ⟨a.property.1,a.property.2.le⟩

theorem boundary_zero_window {δ : FM} (w : OrderedWeakPair.{0} i γ 0 δ)
    (t : ℝ≥0) (L : ℝ) :
    letI := w.m
    originalWindow w t L = w.P.real {ω | 0 < (w.X t ω : Measure ℝ) (Icc (-L) L)} := by
  letI := w.m
  letI := w.pr
  have lower : w.U = 0 := by
    rcases w.lower with ⟨ne,_⟩|⟨_,z⟩
    · exact (ne rfl).elim
    exact z
  apply measureReal_congr
  filter_upwards [w.split] with ω h
  have e : w.X t ω = w.Z t ω := by
    have a := h t
    rw [lower] at a
    exact a.trans (zero_add _)
  simp only [e]

set_option maxHeartbeats 1600000 in
theorem boundary_windows_from_increments (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : boundaryIncrementPairs i γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    boundaryWindowPairs.{0} i γ b := by
  obtain ⟨D,R,C,_,_,cp,est⟩ :=
    difference_survival_original.{0} (boundary_ordered_alpha_range i) hg
  have ht := sub_pos.mpr hb.2
  have le : 1-b ≤ 1 := sub_le_self _ hb.1.le
  intro L _
  refine ⟨C (1-b) L,(cp _ _).le,?_⟩
  intro ν δ hn
  by_cases hν : ν = 0
  · subst ν
    obtain ⟨w⟩ := Theory09.ordered_power_pair hg 0 δ
    letI := w.m
    letI := w.pr
    letI := w.rc
    letI := w.ic
    have pow : orderedWeak i γ w.P w.F δ w.X := by
      simpa only [zero_add] using w.upper
    have law := boundary_ordered_as_power pow
    refine ⟨w,?_⟩
    rw [boundary_zero_window]
    exact ((est (P:=w.P) (F:=w.F) (δ:=δ) (Z:=w.X) (Or.inl law)).2 (1-b) ht le L).2
  obtain ⟨Ω,m,P,pr,F,ic,rc,X,U,Z,top,low,split,inc⟩ := h ν δ hν hn
  let w : OrderedWeakPair.{0} i γ ν δ :=
    { Ω := Ω, m := m, P := P, F := F, X := X, U := U, Z := Z
      upper := top, lower := Or.inl ⟨hν,low⟩, adapted := inc.adapted, split := split }
  exact ⟨w,((est (P:=P) (F:=F) (δ:=δ) (Z:=Z) (Or.inr inc)).2 (1-b) ht le L).2⟩

theorem boundary_local_survival_from_increments (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : boundaryIncrementPairs i γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b :=
  boundary_local_survival hg hb (boundary_windows_from_increments hg h hb)

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u₀ : Paths.Field Ω} {T : ℝ}

set_option maxHeartbeats 3000000 in
theorem boundary_law_from_increments (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (sol : BoundaryPower P F μ X u₀ (orderedKernel.{v} i hg) (orderedAlpha i) γ)
    (ht : 0 < T) (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (survival : boundaryIncrementPairs i γ)
    (compactLaw : boundaryCompactTransport (orderedKernel.{v} i hg)
      (powerIndex (orderedAlpha i) γ) b) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    Real.sqrt b < r ∧ ρ ∈ Ioo (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    ∃ Φ : FM → ℝ, Measurable Φ ∧ @Measurable FM ℝ (borel FM) inferInstance Φ ∧ Φ 0 = 0 ∧
      (∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν) ∧ (∀ ν, ν ≠ 0 → 0 < Φ ν) ∧
      (⨆ ν : State, Φ ν.val / wide ν.val) = 1 ∧ positiveBoxes Φ ∧
      (∃ D, 0 ≤ D ∧ spectralHolder Φ D (1/8)) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s Φ ν = s ^ ρ * Φ ν) ∧
      ∃ B : Ω → Measure ℝ, (∀ w, IsLocallyFiniteMeasure (B w)) ∧
        (∀ᵐ w ∂P, CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
        boundaryMeasuredLaw P F K μ X T B ∧
        ∀ B' : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧
          CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
            (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B' w)) →
          B =ᵐ[P] B' ∧ P.map B = P.map B' ∧ boundaryMeasuredLaw P F K μ X T B' := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  exact ordered_boundary_dyadic_and_support hg sol ht hb
    (boundary_windows_from_increments hg survival bi) compactLaw

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_ordered_as_power
#print axioms Unified.Local17.Physical.boundary_ordered_as_power
#check @Unified.Local17.Physical.boundary_ordered_alpha_range
#print axioms Unified.Local17.Physical.boundary_ordered_alpha_range
#check @Unified.Local17.Physical.boundary_zero_window
#print axioms Unified.Local17.Physical.boundary_zero_window
#check @Unified.Local17.Physical.boundary_windows_from_increments
#print axioms Unified.Local17.Physical.boundary_windows_from_increments
#check @Unified.Local17.Physical.boundary_local_survival_from_increments
#print axioms Unified.Local17.Physical.boundary_local_survival_from_increments
#check @Unified.Local17.Physical.boundary_law_from_increments
#print axioms Unified.Local17.Physical.boundary_law_from_increments
