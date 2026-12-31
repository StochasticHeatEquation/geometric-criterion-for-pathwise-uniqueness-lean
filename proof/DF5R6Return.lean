import DF5R6Dirac

/-! Exact identity of the physical Dirac probe and the return test. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local19
open Unified.Local17 Unified.Local17.Physical
open CriticalGeometry.DF5
set_option maxHeartbeats 780000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {k α γ h c C ρ : ℝ}


def ProbeConclusion (P : Measure Ω) (X : Paths.Process Ω) (K : Law) (k ρ c C : ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → h ≤ 1 → Integrable (returnValue X k h) P ∧
    (∫ ω, returnValue X k h ω ∂P) = readDirac K k h ∧
    c*h^ρ ≤ (∫ ω, returnValue X k h ω ∂P) ∧ (∫ ω, returnValue X k h ω ∂P) ≤ C*h^ρ) ∧
  PhysicalRate P X k ρ ∧ (∀ σ : ℝ, PhysicalRate P X k σ ↔ σ = ρ)

theorem actual_probe_bounds (hc : 0 < c) (h : probeTwoSided K k ρ c C) :
    ProbeBounds K k ρ :=
  ⟨c,C,hc,fun t ht hb => by simpa only [dirac_probe_eq] using h t ht hb⟩

theorem dirac_probe_conclusion (px : Paths.PathData P F α point X u)
    (law : ∀ t, P.map (X t) = K t point)
    (hc : 0 < c) (h : probeTwoSided K k ρ c C) :
    ProbeConclusion P X K k ρ c C := by
  have bounds (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
      c*t^ρ ≤ (∫ ω, returnValue X k t ω ∂P) ∧ (∫ ω, returnValue X k t ω ∂P) ≤ C*t^ρ := by
    rw [(weak_dirac_probe_rate px law ht k).2]
    exact h t ht hu
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have r : PhysicalRate P X k ρ := by
    refine ⟨c,C,hc,?_⟩
    filter_upwards [self_mem_nhdsWithin,near] with t ht hu
    exact bounds t ht hu.le
  refine ⟨fun t ht hu => ⟨(weak_dirac_probe_rate px law ht k).1,
    (weak_dirac_probe_rate px law ht k).2,bounds t ht hu⟩,r,?_⟩
  intro σ
  constructor
  · rintro ⟨a,B,ha,hs⟩
    obtain ⟨d,D,hd,hr⟩ := r
    exact returnUnique (f:=fun t => ∫ ω, returnValue X k t ω ∂P)
      (C:=B) (D:=D) ha hd hs hr
  · rintro rfl
    exact r

variable [F.IsRightContinuous] [F.IsComplete P]

open SHEClosed.Actual.Regularity

theorem white_dirac_probe_rate {W : WhiteNoise P F} (hg : 1/2 ≤ γ ∧ γ < 1)
    (sol : Gaussian.WeakSolution W γ point X u) (hc : 0 < c)
    (h : probeTwoSided (Shift.whiteKernel.{z} hg) (powerIndex 2 γ) ρ c C) :
    ProbeConclusion P X (Shift.whiteKernel.{z} hg) (powerIndex 2 γ) ρ c C := by
  have hs := (gaussian_iff point_ne).mpr sol
  have law := Shift.white_from_state (Shift.white_start_iff.mp hs).2
  rw [Theory15.white_universe.{w,z} hg] at law
  exact dirac_probe_conclusion hs.paths law hc h

theorem jump_dirac_probe_rate {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hg : 1/a.val ≤ γ ∧ γ < 1) (sol : Stable.LocalWeakSolution D γ point X u) (hc : 0 < c)
    (h : probeTwoSided (Shift.jumpKernel.{z} (b:=a) hg) (powerIndex a.val γ) ρ c C) :
    ProbeConclusion P X (Shift.jumpKernel.{z} (b:=a) hg) (powerIndex a.val γ) ρ c C := by
  have hs := (stable_iff point_ne).mpr sol
  have law := Shift.jump_from_state (Shift.jump_start_iff.mp hs).2
  rw [Theory15.jump_universe.{w,z} (b:=a) hg] at law
  exact dirac_probe_conclusion hs.paths law hc h

theorem white_return_of_probe (hg : 1/2 ≤ γ ∧ γ < 1) (hc : 0 < c)
    (h : probeTwoSided (Shift.whiteKernel.{z} hg) (powerIndex 2 γ) ρ c C) :
    WhiteReturn.{w} γ ρ := by
  intro S mS Q iQ G rg cg W A f hx
  exact (white_dirac_probe_rate hg hx hc h).2.1

theorem jump_return_of_probe (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1) (hc : 0 < c)
    (h : probeTwoSided (Shift.jumpKernel.{z} (b:=a) hg) (powerIndex a.val γ) ρ c C) :
    JumpReturn.{w} a γ ρ := by
  intro S mS Q iQ G rg cg D A f hx
  exact (jump_dirac_probe_rate hg hx hc h).2.1

end Unified.Local19

#check @Unified.Local19.ProbeConclusion
#print axioms Unified.Local19.ProbeConclusion
#check @Unified.Local19.actual_probe_bounds
#print axioms Unified.Local19.actual_probe_bounds
#check @Unified.Local19.dirac_probe_conclusion
#print axioms Unified.Local19.dirac_probe_conclusion
#check @Unified.Local19.white_dirac_probe_rate
#print axioms Unified.Local19.white_dirac_probe_rate
#check @Unified.Local19.jump_dirac_probe_rate
#print axioms Unified.Local19.jump_dirac_probe_rate
#check @Unified.Local19.white_return_of_probe
#print axioms Unified.Local19.white_return_of_probe
#check @Unified.Local19.jump_return_of_probe
#print axioms Unified.Local19.jump_return_of_probe
