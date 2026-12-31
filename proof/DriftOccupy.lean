import ScoreGap
import CausalBound

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Local16 (driver canonical_l1 cost_cover)
variable {b a : State I} {R : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ}
    {G : Measure Stable.Point → ℝ} {C : ℝ}

open Unified.Stable.Laplace Unified.BridgeScale
variable {w : Measure Stable.Point × Stable.Point → ℝ}

abbrev sliceClock (s t : ℝ≥0) := Unified.Theory11.clock.restrict (Ioc s t)

instance slice_finite (s t : ℝ≥0) : IsFiniteMeasure (sliceClock s t) := by
  apply isFiniteMeasure_restrict.mpr
  by_cases h : s ≤ t
  · rw [clock_Ioc h]
    exact ENNReal.ofReal_ne_top
  · simp [Ioc_eq_empty (not_lt_of_ge (le_of_not_ge h))]

theorem coord_mean (ha : 0 ≤ a) (h : Forever M N (fun _ => 0) (fun _ => a) X)
    (i : I) (t : ℝ≥0) :
    Integrable (fun ω => X ω t i) P ∧ (∫ ω, ‖X ω t i‖ ∂P) ≤ ∑ j, a j := by
  have hm := marked_total_bound ha h t
  have hl : ∀ᵐ ω ∂P, ‖X ω t i‖ ≤ ∑ j, X ω t j := by
    filter_upwards [forever_order (isStoppingTime_const F 0) h h] with ω hw
    have hpos := (hw le_rfl t bot_le).2 ha
    rw [Real.norm_of_nonneg (hpos i)]
    exact Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  have hi : Integrable (fun ω => X ω t i) P := hm.1.mono'
    ((measurable_pi_apply i).comp (((h t).adapted t).mono (F.le _) le_rfl)).aestronglyMeasurable hl
  exact ⟨hi,(integral_mono_ae hi.norm hm.1 hl).trans hm.2⟩

theorem coord_occ (ha : 0 ≤ a) (h : Forever M N (fun _ => 0) (fun _ => a) X)
    (i : I) (s t : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω => X z.2 z.1 i) ((sliceClock s t).prod P) := by
  have hm := ((measurable_pi_apply i).comp (marked_joint_meas h)).aestronglyMeasurable
    (μ := (sliceClock s t).prod P)
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun u => (coord_mean ha h i u).1,?_⟩
  refine (integrable_const (∑ j, a j)).mono'
    (hm.norm.integral_prod_right') (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (coord_mean ha h i u).2

theorem heat_occ (ha : 0 ≤ a) (h : Forever M N (fun _ => 0) (fun _ => a) X)
    (i : I) (s t : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω => heat M (X z.2 z.1) i) ((sliceClock s t).prod P) := by
  have hi (j : ℤ) :
      Integrable (fun z : ℝ≥0 × Ω => Unified.Theory11.ext0 (X z.2 z.1) j) ((sliceClock s t).prod P) := by
    by_cases hj : j ∈ I
    · simpa only [Unified.Theory11.ext0,dite_eq_left hj] using coord_occ ha h ⟨j,hj⟩ s t
    · simp [Unified.Theory11.ext0,hj]
  exact (((hi _).add (hi _)).sub ((coord_occ ha h i s t).const_mul 2)).div_const _

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.coord_mean
#print axioms Unified.Theory12.DC30.coord_mean
#check Unified.Theory12.DC30.coord_occ
#print axioms Unified.Theory12.DC30.coord_occ
#check Unified.Theory12.DC30.heat_occ
#print axioms Unified.Theory12.DC30.heat_occ
