import DotStopRoute
import Unified.Local16.VectorAdapt

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1300000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t T : ℝ≥0} {Y : Ω → ℝ}

/-- An increment with zero integral on all past events. -/
def Increment (F : Filtration ℝ≥0 m) (P : Measure Ω) (s t : ℝ≥0) (Y : Ω → ℝ) : Prop :=
  Measurable[F t] Y ∧ Integrable Y P ∧ ∀ A : Set Ω, MeasurableSet[F s] A →
    (∫ ω in A, Y ω ∂P) = 0

/-- This is the exact test quantifier of AnyRank.Stability.Centered.
In particular Ito.right, Ito.mem and Ito.centered are sufficient. -/
theorem projected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {v : Ω → E} (h : E) (right : Measurable[F t] v) (hi : MemLp v 2 P)
    (center : ∀ y : Ω → E, Measurable[F s] y → MemLp y 2 P →
      ∫ ω, ⟪y ω,v ω⟫ ∂P = 0) :
    Increment F P s t (fun ω => ⟪h,v ω⟫) := by
  have hc : MemLp (fun _ : Ω => h) 2 P := memLp_const _
  refine ⟨?_,?_,?_⟩
  · let : MeasurableSpace Ω := F t
    exact (show Continuous (fun x : E => ⟪h,x⟫) by fun_prop).measurable.comp right
  · refine (L2.integrable_inner (𝕜:=ℝ) (hc.toLp _) (hi.toLp _)).congr ?_
    filter_upwards [hc.coeFn_toLp,hi.coeFn_toLp] with ω hh hv
    rw [hh,hv]
  · intro A hA
    have hm := F.le s _ hA
    have hz := center (A.indicator fun _ => h)
      (measurable_const.indicator hA) (hc.indicator hm.nullMeasurableSet)
    rw [← integral_indicator hm]
    refine Eq.trans (integral_congr_ae ?_) hz
    filter_upwards with ω
    by_cases hw : ω ∈ A <;> simp [hw]

variable [F.IsComplete P]

theorem replace_ae (h : Increment F P s t Y) {Z : Ω → ℝ} (hz : Z =ᵐ[P] Y) :
    Increment F P s t Z := by
  refine ⟨?_,h.2.1.congr hz.symm,fun A hA => (integral_congr_ae
    (ae_restrict_of_ae hz)).trans (h.2.2 A hA)⟩
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (h.1 hB)
  filter_upwards [hz] with ω hw
  exact show Z ω ∈ B ↔ Y ω ∈ B by rw [hw]

/-- A subsequence converging almost surely and in L¹ suffices. Each finite
rank, partition and projection may depend on the interval. -/
theorem limit_increment {Z : ℕ → Ω → ℝ} (h : ∀ n, Increment F P s t (Z n))
    (hw : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω)))
    (hi : ∀ n, Integrable (fun ω => Y ω - Z n ω) P)
    (hl : Tendsto (fun n => ∫ ω, |Y ω - Z n ω| ∂P) atTop (𝓝 0)) :
    Increment F P s t Y := by
  have hy : Integrable Y P := by
    simpa only [Pi.add_def,sub_add_cancel] using (hi 0).add (h 0).2.1
  refine ⟨Control.adapted_limit P (fun n => (h n).1) hw,hy,?_⟩
  intro A hA
  have hh (n : ℕ) : |∫ ω in A, Y ω ∂P| ≤ ∫ ω, |Y ω - Z n ω| ∂P := by
    have he : (∫ ω in A, Y ω ∂P) = ∫ ω in A, Y ω - Z n ω ∂P := by
      rw [integral_sub hy.integrableOn (h n).2.1.integrableOn,(h n).2.2 A hA,sub_zero]
    rw [he,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact setIntegral_le_integral (hi n).abs (ae_of_all _ (fun _ => abs_nonneg _))
  exact abs_nonpos_iff.mp (ge_of_tendsto' hl hh)

theorem clipped_martingale {Z : ℝ≥0 → Ω → ℝ} (h₀ : Z 0 =ᵐ[P] fun _ => 0)
    (hc : ∀ t, Z (min t T) = Z t)
    (h : ∀ s t, s ≤ t → t ≤ T → Increment F P s t (fun ω => Z t ω - Z s ω)) :
    Martingale Z F P := by
  have hZ (t : ℝ≥0) : Increment F P 0 (min t T) (Z t) := by
    refine replace_ae (h 0 (min t T) bot_le (min_le_right ..)) ?_
    filter_upwards [h₀] with ω hw
    rw [hc,hw,sub_zero]
  have hm (t) : Measurable[F t] (Z t) :=
    (hZ t).1.mono (F.mono (min_le_left ..)) le_rfl
  have hi (t) := (hZ t).2.1
  refine ⟨fun t => (hm t).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hm s).aestronglyMeasurable).symm
  intro A hA _
  rcases le_total s T with hs | hs
  · have hz := (h s (min t T) (le_min hst hs) (min_le_right ..)).2.2 A hA
    rw [hc,integral_sub (hi t).integrableOn (hi s).integrableOn] at hz
    exact (sub_eq_zero.mp hz).symm
  · rw [← hc t,← hc s,min_eq_right hs,min_eq_right (hs.trans hst)]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
