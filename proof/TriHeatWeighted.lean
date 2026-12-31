import TriHeatSigned

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

def Weighted (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : ℝ≥0) (η : ℝ)
    (f : ScalarField Ω) : Prop :=
  PredictableField F f ∧ normη P S η f ≠ ∞

theorem energy_fin (nf : normη P S η f ≠ ∞) : LinearInputs16.energy P S η f ≠ ∞ := by
  intro he
  apply nf
  rw [normη,he,ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem pred_add (hf : PredictableField F f) (hg : PredictableField F g) :
    PredictableField F (f + g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.add hf hg

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem pred_sub (hf : PredictableField F f) (hg : PredictableField F g) :
    PredictableField F (f - g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.sub hf hg

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Weighted.field (hf : Weighted P F S η f) (hη : 0 < η) :
    Group16Stop.FieldL2 P F S f := by
  have : SFinite (Clock.spaceTime S) := by unfold Clock.spaceTime; infer_instance
  have hm : Measurable (fun ω => LinearInputs16.cost S η (slice f ω)) :=
    ((((wm _).comp measurable_snd).mul
      (Tail.Pred.meas (H:=f) hf.1)).eNorm.pow_const (2:ℕ)).lintegral_prod_right'
  refine ⟨hf.1,?_⟩
  filter_upwards [ae_lt_top hm (energy_fin hf.2)] with ω hw
  exact cost_mem (Couple.Lip.slice_meas (H:=f) hf.1 ω) hw.ne hη

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Weighted.add (hf : Weighted P F S η f) (hg : Weighted P F S η g) :
    Weighted P F S η (f + g) :=
  ⟨pred_add hf.1 hg.1,ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2,hg.2⟩)
    (norm_add hf.1 hg.1 S η)⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Weighted.sub (hf : Weighted P F S η f) (hg : Weighted P F S η g) :
    Weighted P F S η (f - g) := by
  refine ⟨pred_sub hf.1 hg.1,ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hf.2,hg.2⟩) ?_⟩
  rw [norm_eq (pred_sub hf.1 hg.1),norm_eq hf.1,norm_eq hg.1]
  have he : scaled η (f-g) = scaled η f - scaled η g := by
    funext z
    simp [scaled,slice,mul_sub]
  rw [he]
  exact eLpNorm_sub_le (by norm_num)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem norm_le_of_field {l : ℝ} (hf : PredictableField F f) (hg : PredictableField F g)
    (H : ∀ t ω y, ‖f t ω y‖ ≤ l * ‖g t ω y‖) :
    normη P S η f ≤ ENNReal.ofReal l * normη P S η g := by
  rw [norm_eq hf,norm_eq hg]
  have hm : Measurable (scaled η f) :=
    ((wm _).comp measurable_snd).mul (Tail.Pred.meas (H:=f) hf)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_) _
  rw [scaled,scaled,norm_mul,norm_mul,mul_left_comm l]
  exact mul_le_mul_of_nonneg_left (H _ _ _) (norm_nonneg _)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Weighted.gField_mem (hf : Weighted P F S η f) (h : RootAux.Admissible a γ)
    (hk : 0 < k) (hu : Paths.PredictableField F.predictable u) :
    Weighted P F S η (gField h k u f) := by
  have hp := pred_gField h k hu hf.1
  refine ⟨hp,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2)
    (norm_le_of_field (l:=(constants h).slope k) hp hf.1 ?_)⟩
  intro t ω y
  have hc := coeffRatio_spec h hk u f t ω y
  rw [← hc.2,norm_mul,Real.norm_eq_abs,abs_of_nonneg hc.1.1]
  exact mul_le_mul_of_nonneg_right hc.1.2 (norm_nonneg _)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem gField_difference (hf : PredictableField F f) (hg : PredictableField F g)
    (h : RootAux.Admissible a γ) (hk : 0 < k) (hu : Paths.PredictableField F.predictable u) :
    normη P S η (gField h k u f - gField h k u g) ≤
      ENNReal.ofReal ((constants h).slope k) * normη P S η (f - g) :=
  norm_le_of_field (pred_sub (pred_gField h k hu hf) (pred_gField h k hu hg))
    (pred_sub hf hg) (gField_lip h hk u f g)

theorem norm_congr (he : ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S] slice g ω) :
    normη P S η f = normη P S η g := by
  unfold normη LinearInputs16.energy
  congr 1
  apply lintegral_congr_ae
  filter_upwards [he] with ω hw
  exact cost_congr hw η

end SHEUnified.TriHeat
end
