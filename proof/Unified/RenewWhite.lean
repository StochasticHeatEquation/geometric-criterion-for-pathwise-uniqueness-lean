import Unified.RenewGrid
import Unified.RenewLaw
import Unified.RenewRectangle
import Unified.RenewConverge
import Unified.RenewWalsh

/-! A shifted white noise on the original space. Each observation is obtained
by convergence in probability of countable stopping-time approximants. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (W : WhiteNoise P F) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

theorem rect_limit (D : SpatialCell) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (stoppedWhite W (up_stop hτ n) (up_count τ n)).value
      (D.rectangle s t) ω) atTop (𝓝 (localIntegral W (hD F D) (lD P D) (τ ω + t) ω -
        localIntegral W (hD F D) (lD P D) (τ ω + s) ω)) := by
  filter_upwards [ae_all_iff.mpr fun n => rect_countable W (up_stop hτ n) (up_count τ n) D s t hst]
    with ω hw
  have hc := (localIntegral_spec W (hD F D) (lD P D)).1.1 ω
  simp_rw [hw]
  exact ((hc.tendsto _).comp ((up_limit τ ω).add_const t)).sub
    ((hc.tendsto _).comp ((up_limit τ ω).add_const s))

theorem observe_exists (A : NoiseSet) :
    ∃ Y : Ω → ℝ, Measurable Y ∧
      TendstoInMeasure P (fun n => (stoppedWhite W (up_stop hτ n) (up_count τ n)).value A)
        atTop Y :=
  value_limit (fun n => stoppedWhite W (up_stop hτ n) (up_count τ n))
    (fun D s t hst => ⟨_,rect_limit W hτ D s t hst⟩) A

def observe (A : NoiseSet) := (observe_exists W hτ A).choose

theorem observe_meas (A : NoiseSet) : Measurable (observe W hτ A) :=
  (observe_exists W hτ A).choose_spec.1

theorem observe_limit (A : NoiseSet) :
    TendstoInMeasure P (fun n => (stoppedWhite W (up_stop hτ n) (up_count τ n)).value A)
      atTop (observe W hτ A) :=
  (observe_exists W hτ A).choose_spec.2

theorem white_factor {ι : Type*} (A : ι → NoiseSet) {s : ℝ≥0}
    (h : ∀ r i, ∀ p ∈ (box r (A i)).carrier, ((r+s:ℝ≥0):ℝ) < p.1)
    {B : Set Ω} (hB : MeasurableSet[filtration hτ s] B) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P (B ∩ samples (observe W hτ) A ⁻¹' S) =
      P B * P (samples W.value A ⁻¹' S) :=
  profile_law (X:=fun n i => (stoppedWhite W (up_stop hτ n) (up_count τ n)).value (A i))
    (Y:=fun i => observe W hτ (A i)) (Z:=fun i => W.value (A i))
    (fun n _ => (stoppedWhite W (up_stop hτ n) (up_count τ n)).measurable _)
    (fun _ => observe_meas W hτ _) (fun _ => W.measurable _)
    (fun _ => observe_limit W hτ _) ((filtration hτ).le s _ hB)
    (fun n _ hs => sample_factor W (up_stop hτ n) (up_count τ n) A h
      (up_le_filtration hτ n s _ hB) hs) S hS

theorem white_law {ι : Type*} (A : ι → NoiseSet) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P (samples (observe W hτ) A ⁻¹' S) = P (samples W.value A ⁻¹' S) := by
  have he := white_factor W hτ A (s:=0)
    (fun r i => by simpa using box_after r (A i)) (B:=univ) MeasurableSet.univ hS
  simpa only [univ_inter, measure_univ, one_mul] using he

theorem white_future (s : ℝ≥0) :
    Indep (filtration hτ s) (futureNoise (observe W hτ) s) P := by
  rw [future_samples,Indep_iff]
  intro B V hB hV
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  rw [white_law W hτ _ hS]
  refine white_factor W hτ _ ?_ hB hS
  exact fun r i => box_future r s _ i.property


def randomWhite : WhiteNoise P (filtration hτ) where
  value := observe W hτ
  measurable := observe_meas W hτ
  gaussian n A c := by
    obtain ⟨v,hv,he⟩ := W.gaussian n A c
    refine ⟨v,hv,?_⟩
    rw [← he]
    ext S hS
    rw [Measure.map_apply (show Measurable (fun ω => ∑ i, c i * observe W hτ (A i) ω) from
          Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (observe_meas W hτ (A i))) hS,
        Measure.map_apply (show Measurable (fun ω => ∑ i, c i * W.value (A i) ω) from
          Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable (A i))) hS]
    have hm : Measurable (fun x : Fin n → ℝ => ∑ i, c i * x i) := by fun_prop
    exact white_law W hτ A (hm hS)
  past s A h := past_limit hτ s (fun n => (stoppedWhite W (up_stop hτ n) (up_count τ n)).past s A h)
    (observe_limit W hτ A)
  future := white_future W hτ

theorem random_white_initial :
    Indep hτ.measurableSpace (MeasurableSpace.comap
      (samples (randomWhite W hτ).value id) inferInstance) P := by
  rw [← zero hτ,Indep_iff]
  intro B V hB hV
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  change P (B ∩ samples (observe W hτ) id ⁻¹' S) =
    P B * P (samples (observe W hτ) id ⁻¹' S)
  rw [white_law W hτ _ hS]
  exact white_factor W hτ id (s:=0) (fun r i => by simpa using box_after r i) hB hS


theorem random_rect : RectShift hτ W (randomWhite W hτ) := by
  intro D s t hst
  obtain ⟨k,hk,he⟩ := (observe_limit W hτ (D.rectangle s t)).exists_seq_tendsto_ae
  filter_upwards [he,rect_limit W hτ D s t hst] with ω hw hv
  exact tendsto_nhds_unique hw (hv.comp hk.tendsto_atTop)

theorem walsh_shift {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H)
    (hl : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral (randomWhite W hτ) (realField hτ h) (local_shift τ hl) t ω =
      localIntegral W h hl (τ ω+t) ω - localIntegral W h hl (τ ω) ω :=
  (random_rect W hτ).localIntegral_shift h hl
end Unified.Shift
