import DotStopRank
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t i j : ℝ≥0} {Y : Ω → ℝ}
set_option maxHeartbeats 1200000

/-- A gradient evaluated at the left endpoint may be random. -/
theorem gradient_read {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {v q : Ω → E} (hst : s ≤ t)
    (hq : Measurable[F s] q) (hq2 : MemLp q 2 P)
    (right : Measurable[F t] v) (hi : MemLp v 2 P)
    (center : ∀ y : Ω → E, Measurable[F s] y → MemLp y 2 P →
      ∫ ω, ⟪y ω,v ω⟫ ∂P = 0) :
    Increment F P s t (fun ω => ⟪q ω,v ω⟫) := by
  refine ⟨?_,?_,?_⟩
  · exact (hq.mono (F.mono hst) le_rfl).inner right
  · refine (L2.integrable_inner (𝕜:=ℝ) (hq2.toLp _) (hi.toLp _)).congr ?_
    filter_upwards [hq2.coeFn_toLp,hi.coeFn_toLp] with ω hh hv
    rw [hh,hv]
  intro A hA
  have hm := F.le s _ hA
  have hz := center (A.indicator q) (hq.indicator hA)
    (hq2.indicator hm.nullMeasurableSet)
  rw [← integral_indicator hm]
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards with ω
  by_cases hw : ω ∈ A <;> simp [hw]

theorem compensated_read {M : ℝ≥0 → Ω → ℝ} (h : Martingale M F P)
    (hst : s ≤ t) :
    Increment F P s t (fun ω => M t ω - M s ω) := by
  refine ⟨(h.stronglyMeasurable t).measurable.sub
    ((h.stronglyMeasurable s).measurable.mono (F.mono hst) le_rfl),
    (h.integrable t).sub (h.integrable s),?_⟩
  intro A hA
  rw [integral_sub (h.integrable t).integrableOn (h.integrable s).integrableOn,
      h.setIntegral_eq hst hA,sub_self]

theorem widen_read (hsi : s ≤ i) (hjt : j ≤ t) (h : Increment F P i j Y) :
    Increment F P s t Y :=
  ⟨h.1.mono (F.mono hjt) le_rfl,h.2.1,fun A hA => h.2.2 A (F.mono hsi A hA)⟩

/-- Each cell may use its own test and integrator. Endpoints may repeat. -/
theorem sum_read {N : ℕ} {u v : Fin N → ℝ≥0} {Z : Fin N → Ω → ℝ}
    (hu : ∀ k, s ≤ u k) (hv : ∀ k, v k ≤ t)
    (h : ∀ k, Increment F P (u k) (v k) (Z k)) :
    Increment F P s t (fun ω => ∑ k, Z k ω) := by
  have hs (k) := widen_read (hu k) (hv k) (h k)
  refine ⟨Finset.measurable_fun_sum _ (fun k _ => (hs k).1),
    integrable_finsetSum _ (fun k _ => (hs k).2.1),?_⟩
  intro A hA
  rw [integral_finsetSum _ (fun k _ => (hs k).2.1.integrableOn)]
  exact Finset.sum_eq_zero fun k _ => (hs k).2.2 A hA

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
