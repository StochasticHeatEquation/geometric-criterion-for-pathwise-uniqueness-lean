import STV8Entry
import Unified.Gain37.Trial

/-! Read the return exponent on the given solution from the unit point mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open SHEClosed.Joint (scaling)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
set_option maxHeartbeats 1500000
universe v w z
variable {α γ ρ c C H q : ℝ}

open Unified.Local17.Physical (powerIndex actualLaw Law white_exists_all jump_exists_all)
open CriticalGeometry (continuousReturn returnTest)
open CriticalGeometry.DF5 (point point_ne PhysicalRate)
open SHEClosed.Actual.Regularity (gaussian_iff stable_iff)

theorem return_on_law28 {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Law}
    (path : Paths.PathData P F α point X u) (law : ∀ t, P.map (X t) = K t point)
    (actual : actualLaw.{z} K α γ) (rate : PhysicalRate P X (scaling α γ) ρ) :
    ManyLog.Return.{z} α γ ρ := by
  obtain ⟨c,C,hc,bound⟩ := rate
  obtain ⟨δ,hδ,small⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp bound
  have hd : 0 < δ := hδ
  refine ⟨K,actual,c,max c C,min δ (1/2),hc,le_max_left _ _,lt_min hd (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro h hh
  have test := small (show h ∈ Ioc (0:ℝ) δ from ⟨hh.1,hh.2.trans (min_le_left _ _)⟩)
  have mx : Measurable (X (1-h).toNNReal) := (path.adapted _).mono (F.le _) le_rfl
  have val := integral_map (μ:=P) mx.aemeasurable
    (continuousReturn hh.1 (powerIndex α γ)).2.aestronglyMeasurable
  rw [law] at val
  simp only [Gain37.kernel_zero] at val
  have obs : c * h^ρ ≤ (∫ w, returnTest (h ^ (-powerIndex α γ) *
      HeatStart.evolve (X (1-h).toNNReal w) h 0) ∂P) ∧
      (∫ w, returnTest (h ^ (-powerIndex α γ) *
      HeatStart.evolve (X (1-h).toNNReal w) h 0) ∂P) ≤ C * h^ρ := test
  simp only [Gain37.kernel_zero] at obs
  rw [← val] at obs
  exact ⟨obs.1,obs.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg hh.1.le _))⟩

theorem from_return28 (ha : RootAux.Admissible α γ) (ret : ReturnExponent.{z} α γ ρ) :
    ManyLog.Return.{z} α γ ρ := by
  obtain ⟨Ω,m,P,pr,F,hc,hr,X,u,eq,rate⟩ := ret
  rcases eq with ⟨rfl,W,sol⟩ | ⟨a,D,rfl,sol⟩
  · have hs := (gaussian_iff point_ne).mpr sol
    have hg : 1/(2:ℝ) ≤ γ ∧ γ < 1 := ⟨ha.power,ha.sub⟩
    exact return_on_law28 hs.paths (Shift.white_from_state (Shift.white_start_iff.mp hs).2)
      (.inl ⟨hg,rfl,rfl,white_exists_all hg⟩) rate
  · have hs := (stable_iff point_ne).mpr sol
    have hg : 1/a.val ≤ γ ∧ γ < 1 := ⟨ha.power,ha.sub⟩
    exact return_on_law28 hs.paths (Shift.jump_from_state (Shift.jump_start_iff.mp hs).2)
      (.inr ⟨a,hg,rfl,rfl,jump_exists_all hg⟩) rate

end DS5.Success.V8
