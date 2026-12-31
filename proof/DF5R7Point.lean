import DF5R6Return

/-! The physical exponent is characterized by its *germ* on the actual
Dirac orbit.  Existence of a weak solution at the point mass is proved
upstream and used in the direction from the universal predicate. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local19
open Unified.Local17 Unified.Local17.Physical
open CriticalGeometry.DF5 SHEClosed.Actual.Regularity
set_option maxHeartbeats 850000
universe w z

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {k α γ h c C ρ σ : ℝ}

def diracRate (K : Law) (k ρ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    c*h^ρ ≤ readDirac K k h ∧ readDirac K k h ≤ C*h^ρ

theorem physical_iff_dirac (px : Paths.PathData P F α point X u)
    (law : ∀ t, P.map (X t) = K t point) :
    PhysicalRate P X k ρ ↔ diracRate K k ρ := by
  have eq (h : ℝ) (hh : 0 < h) := (weak_dirac_probe_rate px law hh k).2
  constructor
  · rintro ⟨a,b,ha,hab⟩
    refine ⟨a,b,ha,?_⟩
    filter_upwards [self_mem_nhdsWithin,hab] with h hh bound
    rw [← eq h hh]
    exact bound
  rintro ⟨a,b,ha,hab⟩
  refine ⟨a,b,ha,?_⟩
  filter_upwards [self_mem_nhdsWithin,hab] with h hh bound
  rw [← eq h hh] at bound
  exact bound

theorem white_iff_dirac (hg : 1/2 ≤ γ ∧ γ < 1) :
    WhiteReturn.{w} γ ρ ↔ diracRate (Shift.whiteKernel.{z} hg) (powerIndex 2 γ) ρ := by
  constructor
  · intro h
    obtain ⟨S,mS,Q,p,G,r,c,W,A,v,sol⟩ := white_exists_all.{w} hg point point_ne
    have law := Shift.white_from_state (Shift.white_start_iff.mp sol).2
    rw [Theory15.white_universe.{w,z} hg] at law
    exact (physical_iff_dirac sol.paths law).mp (h sol.weakSolution)
  intro h S mS Q p G r c W A v sol
  have hx := (gaussian_iff point_ne).mpr sol
  have law := Shift.white_from_state (Shift.white_start_iff.mp hx).2
  rw [Theory15.white_universe.{w,z} hg] at law
  exact (physical_iff_dirac hx.paths law).mpr h

theorem jump_iff_dirac (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1) :
    JumpReturn.{w} a γ ρ ↔ diracRate (Shift.jumpKernel.{z} (b:=a) hg) (powerIndex a.val γ) ρ := by
  constructor
  · intro h
    obtain ⟨S,mS,Q,p,G,r,c,D,A,v,sol⟩ := jump_exists_all.{w} (a:=a) hg point point_ne
    have law := Shift.jump_from_state (Shift.jump_start_iff.mp sol).2
    rw [Theory15.jump_universe.{w,z} (b:=a) hg] at law
    exact (physical_iff_dirac sol.paths law).mp (h sol.weakSolution)
  intro h S mS Q p G r c D A v sol
  have hx := (stable_iff point_ne).mpr sol
  have law := Shift.jump_from_state (Shift.jump_start_iff.mp hx).2
  rw [Theory15.jump_universe.{w,z} (b:=a) hg] at law
  exact (physical_iff_dirac hx.paths law).mpr h

theorem dirac_unique (p : diracRate K k ρ) (q : diracRate K k σ) : ρ = σ := by
  obtain ⟨a,b,ha,hb⟩ := p
  obtain ⟨c,d,hc,hd⟩ := q
  exact returnUnique (f:=readDirac K k) (C:=b) (D:=d) ha hc hb hd

theorem dirac_of_spectral (hc : 0 < c) (h : probeTwoSided K k ρ c C) :
    diracRate K k ρ := by
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  refine ⟨c,C,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,near] with t ht hu
  exact h t ht hu.le

theorem white_identify (hg : 1/2 ≤ γ ∧ γ < 1) :
    ∀ ρ : ℝ, WhiteReturn.{w} γ ρ → ∀ σ c C : ℝ, 0 < c →
      probeTwoSided (Shift.whiteKernel.{z} hg) (powerIndex 2 γ) σ c C → ρ = σ := by
  intro l hl q d D hd h
  exact dirac_unique ((white_iff_dirac.{w,z} hg).mp hl) (dirac_of_spectral hd h)

theorem jump_identify (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1) :
    ∀ ρ : ℝ, JumpReturn.{w} a γ ρ → ∀ σ c C : ℝ, 0 < c →
      probeTwoSided (Shift.jumpKernel.{z} (b:=a) hg) (powerIndex a.val γ) σ c C → ρ = σ := by
  intro l hl q d D hd h
  exact dirac_unique ((jump_iff_dirac.{w,z} a hg).mp hl) (dirac_of_spectral hd h)

end Unified.Local19

#check @Unified.Local19.diracRate
#print axioms Unified.Local19.diracRate
#check @Unified.Local19.physical_iff_dirac
#print axioms Unified.Local19.physical_iff_dirac
#check @Unified.Local19.white_iff_dirac
#print axioms Unified.Local19.white_iff_dirac
#check @Unified.Local19.jump_iff_dirac
#print axioms Unified.Local19.jump_iff_dirac
#check @Unified.Local19.dirac_unique
#print axioms Unified.Local19.dirac_unique
#check @Unified.Local19.dirac_of_spectral
#print axioms Unified.Local19.dirac_of_spectral
#check @Unified.Local19.white_identify
#print axioms Unified.Local19.white_identify
#check @Unified.Local19.jump_identify
#print axioms Unified.Local19.jump_identify
