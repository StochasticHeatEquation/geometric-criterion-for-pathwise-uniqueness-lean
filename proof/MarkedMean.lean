import SumDrain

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

open ProbabilityTheory Unified.Stable.Laplace Unified.BridgeScale

open Unified.Local16 (driver cost_martingale cost_cover)

theorem stopped_upper {H : Ω → ℝ≥0 → ℝ → ℝ} {R : ℝ≥0 → Ω → ℝ}
    (h : Compensated N (driver H) R) {C : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hz : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω ∧ Z t ω ≤ C + (R t ω - R 0 ω))
    (t : ℝ≥0) : (∫⁻ ω, ENNReal.ofReal (Z t ω) ∂P) ≤ ENNReal.ofReal C := by
  let U := fun (n : ℕ) (s : ℝ≥0) (ω : Ω) => R (min (costStop α (driver H) n ω) s) ω
  let B := fun (n : ℕ) (ω : Ω) => C + (U n t ω - U n 0 ω)
  have hm (n) : Martingale (U n) F P := cost_martingale h n
  have hi (n) : Integrable (B n) P :=
    (integrable_const C).add (((hm n).integrable t).sub ((hm n).integrable 0))
  have hn (n) : 0 ≤ᵐ[P] B n := by
    filter_upwards [hz] with ω hw
    have hv := hw (min (costStop α (driver H) n ω) t)
    simpa [B,U] using hv.1.trans hv.2
  have he (n) : (∫⁻ ω, ENNReal.ofReal (B n ω) ∂P) = ENNReal.ofReal C := by
    have hmart := (hm n).setIntegral_eq (show 0 ≤ t from bot_le) MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ] at hmart
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    unfold B
    have hu : Integrable (fun ω => U n t ω - U n 0 ω) P :=
      ((hm n).integrable t).sub ((hm n).integrable 0)
    rw [integral_add (integrable_const C) hu,
      integral_sub ((hm n).integrable t) ((hm n).integrable 0),hmart]
    simp
  have mb (n) : Measurable (fun ω => ENNReal.ofReal (B n ω)) :=
    (measurable_const.add ((((hm n).1 t).measurable.mono (F.le t) le_rfl).sub
      (((hm n).1 0).measurable.mono (F.le 0) le_rfl))).ennreal_ofReal
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) mb).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall fun n => (he n).le))))
  filter_upwards [cost_cover h t,hz] with ω hw hv
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hw] with n hn
  apply ENNReal.ofReal_le_ofReal
  simpa [B,U,min_eq_right hn] using (hv t).2

theorem marked_total_bound {a : State I} (ha : 0 ≤ a)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X) (t : ℝ≥0) :
    Integrable (fun ω => ∑ i, X ω t i) P ∧
      (∫ ω, ∑ i, X ω t i ∂P) ≤ ∑ i, a i := by
  obtain ⟨H,R,h,he⟩ := sum_drain ha hx
  have hb := stopped_upper (Z := fun t ω => ∑ i, X ω t i) h he t
  have hp : 0 ≤ᵐ[P] (fun ω => ∑ i, X ω t i) := he.mono fun ω hw => (hw t).1
  have hm : Measurable (fun ω => ∑ i, X ω t i) :=
    Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).comp (((hx t).adapted t).mono (F.le t) le_rfl))
  have hi : Integrable (fun ω => ∑ i, X ω t i) P := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    apply lt_of_le_of_lt _ (hb.trans_lt ENNReal.ofReal_lt_top)
    apply lintegral_mono_ae
    filter_upwards [hp] with ω hw
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg hw]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hb
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ha i)).mp hb⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.stopped_upper
#print axioms Unified.Theory12.DC30.stopped_upper
#check Unified.Theory12.DC30.marked_total_bound
#print axioms Unified.Theory12.DC30.marked_total_bound
