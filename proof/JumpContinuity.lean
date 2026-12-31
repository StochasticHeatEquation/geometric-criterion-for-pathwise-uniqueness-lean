import MarkedMean
import Unified.Local16.Atom
import OccupyWhite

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

open Unified.Local16 (fibre compensated_fibre)

theorem marked_continuous_at {a : State I}
    (hx : Forever M N (fun _ => 0) (fun _ => a) X) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ContinuousAt (X ω) t := by
  have ca := (hx t).paths
  have hn : ∀ᵐ ω ∂P, N.N ω (fibre t) = 0 :=
    N.N_null_of_intensity_null (measurable_fst (measurableSet_singleton t))
      (time_fibre_null α t)
  have lim (i : I) : ∀ᵐ ω ∂P, 0 < t →
      Tendsto (fun u => X ω u i) (𝓝[<] t) (𝓝 (X ω t i)) := by
    obtain ⟨R,hR,_,_,eq⟩ := (hx t).equation i
    filter_upwards [compensated_fibre hR,eq,hn] with ω h e nz ht
    have hT : t ≤ 0 + t := by simp
    have he := e t ⟨ht.le,hT⟩
    have hr := h t ht
    rw [Measure.restrict_eq_zero.mpr nz,integral_zero_measure] at hr
    have hl := (tendsto_const_nhds (x := R t ω)).sub hr
    simp only [sub_sub_cancel,sub_zero] at hl
    have hd := drift_left he.1 ht
    rw [he.2]
    apply ((tendsto_const_nhds.add hd).add (hl.sub_const _)).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (e u ⟨bot_le,(show u < t from hu).le.trans hT⟩).2.symm
  filter_upwards [ae_all_iff.mpr lim] with ω hw
  have hr := continuousWithinAt_Ioi_iff_Ici.mp ((ca ω).isRightContinuous t)
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h|h
  · subst t
    simpa [ContinuousWithinAt,ContinuousAt] using hr
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp (tendsto_pi_nhds.mpr fun i => hw i h),hr⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.marked_continuous_at
#print axioms Unified.Theory12.DC30.marked_continuous_at
