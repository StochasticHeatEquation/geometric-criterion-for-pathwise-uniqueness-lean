import G19OrderedFull
import Unified.Local17.ZoomStart
import Unified.Local17.ZoomJumpStart
import Unified.ResolveDynamics
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab SHEUnified.TriHeat Unified.Local16
open Unified.Local17.Physical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ ν : FiniteMeasure ℝ} {u : Paths.Field Ω} {Z : Paths.Process Ω}
    {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]
    {φ : ℕ → ℕ}

variable {a : Stable.Index} {U : Paths.Process Ω} {z : Paths.Field Ω}

/-- For a constant initial law the uniform moment estimate for the genuine
upper solution bounds the same power of the incremental left density. -/
theorem lower_moment_of_sum {p : Resolve.Parameters}
    (e : Resolve.Evolution p P F (fun _ => μ) U (u+z)) :
    Resolve.UniformMoments P z p.q := by
  obtain ⟨N,hN⟩ := exists_nat_ge (μ.mass:ℝ)
  have ht := e.uniform_moments (L:=N) (ae_of_all _ fun _ => hN)
  intro T hp
  obtain ⟨C,hC,g⟩ := ht T hp
  refine ⟨C,hC,?_⟩
  filter_upwards [g] with x hx
  apply le_trans _ hx
  apply lintegral_mono
  intro t
  apply lintegral_mono
  intro ω
  apply ENNReal.rpow_le_rpow _ (zero_le_one.trans (p.hj.trans p.hjq.le))
  apply ENNReal.coe_le_coe.mpr
  exact le_add_self

theorem white_gap_moments {W B A : WhiteNoise P F}
    (h : WhiteOutput W B A γ μ ν U Z u z) :
    Resolve.UniformMoments P z (Resolve.white γ h.lower.admissible).q :=
  lower_moment_of_sum (Resolve.white_evolution (Local17.Zoom.start_of_weak h.upper))

theorem marked_gap_moments {D B A : MarkedPRM a P F}
    (h : MarkedOutput D B A γ μ ν U Z u z) :
    Resolve.UniformMoments P z (Resolve.jump a γ h.lower.admissible).q :=
  lower_moment_of_sum (Resolve.jump_evolution (Local17.Zoom.Jump.start_of_local h.upper))

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.lower_moment_of_sum
#print axioms SHEUnified.Group19.Triangle.lower_moment_of_sum
#check @SHEUnified.Group19.Triangle.white_gap_moments
#print axioms SHEUnified.Group19.Triangle.white_gap_moments
#check @SHEUnified.Group19.Triangle.marked_gap_moments
#print axioms SHEUnified.Group19.Triangle.marked_gap_moments

