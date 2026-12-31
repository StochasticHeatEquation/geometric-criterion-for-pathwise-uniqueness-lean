import Unified.Local17.OrderedWeakKernel
import Unified.Local18.ActualPositiveBands
import Unified.Theory03.PowerShortIntervalUnit
import Unified.Theory11.DriverUpper
import Unified.Theory14.WeakBoundaryHitUpper

/-! From ordered weak realizations to the three unit-window bounds.
The stochastic basis of a test solution need not be any of the pair spaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
open Unified.Local17.Physical
namespace Unified.Theory11.SpectralCover

universe v
variable {i : Option Stable.Index} {γ : ℝ}

theorem ordered_pair_comparison {μ ν : FM} (p : OrderedWeakPair.{v} i γ μ ν)
    (hm : μ ≠ 0) :
    letI := p.m
    letI := p.pr
    letI := p.rc
    letI := p.ic
    μ + ν ≠ 0 ∧ orderedWeak i γ p.P p.F μ p.U ∧
      ∀ᵐ ω ∂p.P, (p.U 1 ω : Measure ℝ) ≤ (p.X 1 ω : Measure ℝ) := by
  let _ := p.m
  let _ := p.pr
  let _ := p.rc
  let _ := p.ic
  refine ⟨?_, (p.lower.resolve_right fun h => hm h.1).2, ?_⟩
  · intro h
    have le : (μ : Measure ℝ) ≤ ((μ + ν : FM) : Measure ℝ) :=
      Measure.le_add_right le_rfl
    rw [h] at le
    exact hm (Subtype.ext (le_antisymm le (fun _ => bot_le)))
  · filter_upwards [p.split] with ω h
    rw [h 1]
    exact Measure.le_add_right le_rfl

theorem ordered_white_pairs (w : OrderedWeakFamily.{v} none γ) :
    Local18.whitePairs.{v} γ := by
  intro μ ν hm hn
  let p := w μ ν hn
  let _ := p.m
  let _ := p.pr
  let _ := p.rc
  let _ := p.ic
  obtain ⟨nz,low,ord⟩ := ordered_pair_comparison p hm
  obtain ⟨W,u,up⟩ := p.upper
  obtain ⟨V,y,lo⟩ := low
  exact ⟨p.Ω,p.m,p.P,p.pr,p.F,p.ic,p.rc,W,V,p.X,p.U,u,y,
    (SHEClosed.Actual.Regularity.gaussian_iff nz).mpr up,
    (SHEClosed.Actual.Regularity.gaussian_iff hm).mpr lo,ord⟩

theorem ordered_jump_pairs {a : Stable.Index} (w : OrderedWeakFamily.{v} (some a) γ) :
    Local18.jumpPairs.{v} a γ := by
  intro μ ν hm hn
  let p := w μ ν hn
  let _ := p.m
  let _ := p.pr
  let _ := p.rc
  let _ := p.ic
  obtain ⟨nz,low,ord⟩ := ordered_pair_comparison p hm
  obtain ⟨N,u,up⟩ := p.upper
  obtain ⟨M,y,lo⟩ := low
  exact ⟨p.Ω,p.m,p.P,p.pr,p.F,p.ic,p.rc,N,M,p.X,p.U,u,y,
    (SHEClosed.Actual.Regularity.stable_iff nz).mpr up,
    (SHEClosed.Actual.Regularity.stable_iff hm).mpr lo,ord⟩

theorem ordered_power_drivers (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ) :
    Local18.powerDrivers.{v} (orderedKernel.{v} i hg) γ := by
  cases i with
  | none => exact Or.inl ⟨hg,rfl,ordered_white_pairs w⟩
  | some a => exact Or.inr ⟨a,hg,rfl,ordered_jump_pairs w,Theory03.power_root_rule a⟩

/-- These identities include the convention for nonregular finite measures. -/
theorem ordered_hit_read :
    CriticalGeometry.detects 0 1 = unitBoundary ∧
    CriticalGeometry.hitRead 0 1 = unitBoundary.indicator (fun _ => (1 : ℝ)) := by
  have e : CriticalGeometry.detects 0 1 = unitBoundary := by
    unfold CriticalGeometry.detects
    exact driver_unit_event
  exact ⟨e,by rw [CriticalGeometry.hitRead,e]⟩

theorem ordered_unit_hit (K : Law) (μ : FM) :
    CriticalGeometry.unitHit K μ = HOne K μ := by
  rw [CriticalGeometry.unitHit,ordered_hit_read.2,HOne]
  exact integral_indicator_one unitBoundary_meas

theorem ordered_wide (μ : FM) : CriticalGeometry.wide 128 μ = lateV μ := by
  rw [← driver_weight]
  rfl

theorem ordered_weak_hit_upper (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ) :
    let K := orderedKernel.{v} i hg
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ ν, HOne K ν ≤ D * lateV ν) ∧
      (∀ ν, (K 1 ν).real (unitMany 1) ≤ D * lateV ν) ∧
      ∀ ν, CriticalGeometry.unitHit K ν ≤ D * CriticalGeometry.wide 128 ν := by
  obtain ⟨B,hb,bands⟩ := Local18.actual_positive_bands (ordered_actual.{v} hg)
  obtain ⟨D,hd,one,many⟩ := driver_hone_upper (ordered_power_drivers hg w) bands hb
  refine ⟨D,hd,one,many,fun ν => ?_⟩
  rw [ordered_unit_hit,ordered_wide]
  exact one ν

open Unified.Theory14 CriticalGeometry

/-- Fix the constant before the time, initial measure, and weak solution.
The full-ratio estimate is only used for this dimension application. -/
theorem ordered_weak_boundary (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    ∃ D : ℝ, 0 ≤ D ∧ (∀ ν, HOne K ν ≤ D * lateV ν) ∧
    (∀ ν, (K 1 ν).real (unitMany 1) ≤ D * lateV ν) ∧
    (∀ ν, unitHit K ν ≤ D * wide 128 ν) ∧
    ∀ {T ρ A : ℝ} {μ : FM} {Ω : Type v} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {G : Filtration ℝ≥0 m}
      [G.IsRightContinuous] [G.IsComplete P] {X : Paths.Process Ω},
      orderedWeak i γ P G μ X → μ ≠ 0 → 0 < T → 0 < ρ → ρ < 1/2 → 0 ≤ A →
      (∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν, unitQ K k b (wide 128) ν ≤ A * b^ρ * wide 128 ν) →
      BoundaryConclusion P X μ K k T ρ (boundaryCost μ k T ρ A D) := by
  obtain ⟨D,hd,one,many,dom⟩ := ordered_weak_hit_upper hg w
  refine ⟨D,hd,one,many,dom,?_⟩
  intro T ρ A μ Ω m P pr G rc ic X sol hm ht hp hu ha spec
  cases i with
  | none =>
    obtain ⟨W,u,s⟩ := sol
    have h : BoundarySolution P G (orderedKernel.{v} none hg) 2 γ μ X u :=
      Or.inl ⟨W,s,rfl,rfl⟩
    exact weak_boundary_dimension h hm ht hp hu ha hd dom spec
  | some a =>
    obtain ⟨N,u,s⟩ := sol
    have h : BoundarySolution P G (orderedKernel.{v} (some a) hg) a.val γ μ X u :=
      Or.inr ⟨a,N,s,rfl,rfl⟩
    exact weak_boundary_dimension h hm ht hp hu ha hd dom spec

theorem ordered_white_boundary (hg : 1 / 2 ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} none γ) :
    let K := Shift.whiteKernel.{v} hg
    let k := powerIndex 2 γ
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {T ρ A : ℝ} {μ : FM} {Ω : Type v} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {G : Filtration ℝ≥0 m}
      [G.IsRightContinuous] [G.IsComplete P] {X : Paths.Process Ω}
      {u : Paths.Field Ω} {W : WhiteNoise P G},
      Gaussian.WeakSolution W γ μ X u → μ ≠ 0 → 0 < T → 0 < ρ → ρ < 1/2 → 0 ≤ A →
      (∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν, unitQ K k b (wide 128) ν ≤ A * b^ρ * wide 128 ν) →
      BoundaryConclusion P X μ K k T ρ (boundaryCost μ k T ρ A D) := by
  obtain ⟨D,hd,_,_,_,applyD⟩ := ordered_weak_boundary (i := none) hg w
  refine ⟨D,hd,?_⟩
  intro T ρ A μ Ω m P pr G rc ic X u d s hm ht hp hu ha spec
  exact applyD (G := G) (X := X) ⟨d,u,s⟩ hm ht hp hu ha spec

theorem ordered_jump_boundary {a : Stable.Index} (hg : 1 / a.val ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} (some a) γ) :
    let K := Shift.jumpKernel.{v} (b := a) hg
    let k := powerIndex a.val γ
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {T ρ A : ℝ} {μ : FM} {Ω : Type v} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {G : Filtration ℝ≥0 m}
      [G.IsRightContinuous] [G.IsComplete P] {X : Paths.Process Ω}
      {u : Paths.Field Ω} {N : Stable.MarkedPRM a P G},
      Stable.LocalWeakSolution N γ μ X u → μ ≠ 0 → 0 < T → 0 < ρ → ρ < 1/2 → 0 ≤ A →
      (∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν, unitQ K k b (wide 128) ν ≤ A * b^ρ * wide 128 ν) →
      BoundaryConclusion P X μ K k T ρ (boundaryCost μ k T ρ A D) := by
  obtain ⟨D,hd,_,_,_,applyD⟩ := ordered_weak_boundary (i := some a) hg w
  refine ⟨D,hd,?_⟩
  intro T ρ A μ Ω m P pr G rc ic X u d s hm ht hp hu ha spec
  exact applyD (G := G) (X := X) ⟨d,u,s⟩ hm ht hp hu ha spec

end Unified.Theory11.SpectralCover

#check Unified.Theory11.SpectralCover.ordered_pair_comparison
#print axioms Unified.Theory11.SpectralCover.ordered_pair_comparison
#check Unified.Theory11.SpectralCover.ordered_white_pairs
#print axioms Unified.Theory11.SpectralCover.ordered_white_pairs
#check Unified.Theory11.SpectralCover.ordered_jump_pairs
#print axioms Unified.Theory11.SpectralCover.ordered_jump_pairs
#check Unified.Theory11.SpectralCover.ordered_power_drivers
#print axioms Unified.Theory11.SpectralCover.ordered_power_drivers
#check Unified.Theory11.SpectralCover.ordered_hit_read
#print axioms Unified.Theory11.SpectralCover.ordered_hit_read
#check Unified.Theory11.SpectralCover.ordered_unit_hit
#print axioms Unified.Theory11.SpectralCover.ordered_unit_hit
#check Unified.Theory11.SpectralCover.ordered_wide
#print axioms Unified.Theory11.SpectralCover.ordered_wide
#check Unified.Theory11.SpectralCover.ordered_weak_hit_upper
#print axioms Unified.Theory11.SpectralCover.ordered_weak_hit_upper
#check Unified.Theory11.SpectralCover.ordered_weak_boundary
#print axioms Unified.Theory11.SpectralCover.ordered_weak_boundary
#check Unified.Theory11.SpectralCover.ordered_white_boundary
#print axioms Unified.Theory11.SpectralCover.ordered_white_boundary
#check Unified.Theory11.SpectralCover.ordered_jump_boundary
#print axioms Unified.Theory11.SpectralCover.ordered_jump_boundary
#check Unified.Local17.Physical.OrderedWeakFamily
#print axioms Unified.Local17.Physical.OrderedWeakFamily
#check Unified.Local17.Physical.ordered_actual
#print axioms Unified.Local17.Physical.ordered_actual
#check SHEClosed.Actual.Regularity.gaussian_iff
#print axioms SHEClosed.Actual.Regularity.gaussian_iff
#check SHEClosed.Actual.Regularity.stable_iff
#print axioms SHEClosed.Actual.Regularity.stable_iff
#check Unified.Theory03.power_root_rule
#print axioms Unified.Theory03.power_root_rule
#check Unified.Local18.powerDrivers
#print axioms Unified.Local18.powerDrivers
#check Unified.Local18.actual_positive_bands
#print axioms Unified.Local18.actual_positive_bands
#check Unified.Theory11.SpectralCover.driver_hone_upper
#print axioms Unified.Theory11.SpectralCover.driver_hone_upper
#check Unified.Theory11.SpectralCover.driver_unit_event
#print axioms Unified.Theory11.SpectralCover.driver_unit_event
#check Unified.Theory11.SpectralCover.driver_weight
#print axioms Unified.Theory11.SpectralCover.driver_weight
#check CriticalGeometry.unitHit
#print axioms CriticalGeometry.unitHit
#check Unified.Theory14.weak_boundary_dimension
#print axioms Unified.Theory14.weak_boundary_dimension
