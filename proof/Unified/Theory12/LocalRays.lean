import Unified.Theory12.HeatShift
import Unified.Theory12.NativeEnergy

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℝ≥0 → Ω → ℝ → ℝ}

open Couple

variable {H : ℝ≥0 → Ω → ℝ → ℝ}

theorem mem_local_field (hu : PredictableField F H)
    (hi : MemLp (zeroExtendField H) 2 (planeNoise P)) :
    LocallySquareIntegrable P H := by
  intro t
  have ha := hi.comp_measurePreserving (scatter_preserves P)
  filter_upwards [ha.integrable_sq.prod_left_ae] with ω hw
  have hs : MemLp (Lip.slice H ω) 2 (Clock.spaceTime t) := by
    rw [Conv.spaceTime_eq]
    refine (memLp_two_iff_integrable_sq
      (Lip.slice_meas (show Tail.Pred F H from hu) ω).aestronglyMeasurable).mpr ?_
    refine hw.restrict.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    change zeroExtendField H (p.1,ω,p.2) ^ 2 = H p.1.toNNReal ω p.2 ^ 2
    rw [zeroExtendField,ite_eq_left (show 0 ≤ p.1 from hp.1.le)]
  have he := hs.eLpNorm_lt_top
  rw [Lip.norm_energy hu] at he
  intro hh
  rw [hh,ENNReal.top_rpow_of_pos (by norm_num)] at he
  exact lt_irrefl _ he

variable [F.IsRightContinuous] [F.IsComplete P]

omit [F.IsComplete P] in
theorem local_of_clips (hu : PredictableField F u) (hi : LocallySquareIntegrable P u)
    (hh : PredictableField F H)
    (ha : ∀ k : ℕ, MemLp (clip (energyStop u k) (zeroExtendField H)) 2 (planeNoise P)) :
    LocallySquareIntegrable P H := by
  intro t
  have he (k : ℕ) := mem_local_field (hh.stopField (hu.isStoppingTime_energyStop k))
    (P := P) (by rw [clip_eq]; exact ha k) t
  filter_upwards [ae_all_iff.mpr he,(hi.isLocalizingSequence hu).tendsto_top] with ω hw ht
  obtain ⟨k,hk⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have eq : pathEnergy H t ω = pathEnergy (stopField (energyStop u k) H) t ω := by
    unfold pathEnergy
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : (s.toNNReal : WithTop ℝ≥0) ≤ energyStop u k ω :=
      (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans hk.le
    simp only [spatialEnergy, stopField, ite_eq_left
      (show 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ energyStop u k ω from
        ⟨Real.toNNReal_pos.mpr hs.1,hs'⟩)]
  exact eq.symm ▸ hw k

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem ray_source (T ξ γ : ℝ) (hu : PredictableField F u) (p : ℝ × ℝ) :
    ∃ H : ℝ≥0 → Ω → ℝ → ℝ, PredictableField F H ∧ zeroExtendField H = ray T ξ γ u p := by
  let b (q : ℝ × ℝ) := freeImpulse T q.1 q.2 p * Real.sqrt 2
  have hb : Measurable b := by
    simp only [b,free_value]
    refine Measurable.mul (Measurable.ite ((measurable_const.sub measurable_fst)
      measurableSet_Ioo) ?_ measurable_const) measurable_const
    exact heat_joint (measurable_const.sub measurable_fst) measurable_const measurable_snd
  refine ⟨_,white_pred hb (response_pred (convex_univ) ξ γ measurable_id (window_pred T hu)),?_⟩
  ext z
  simp only [white_extend,extend_response,emit,shifted,Set.indicator_univ,b,ray,burn,frame,
    sigma0,mul_assoc]

def clippedLine (W : WhiteNoise P F) (μ : Measure ℝ) (T ξ γ : ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (τ : Ω → WithTop ℝ≥0) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T → ∃ Y, Reads W Y (ray T ξ γ (stopField τ u) p) ∧
    ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      row (frame T u) p ω - lineStart μ p = Y ω

omit [IsFiniteMeasure μ] in
theorem local_line_of_clips (hu : PredictableField F u) (hi : LocallySquareIntegrable P u)
    (ha : ∀ k : ℕ, clippedLine W μ T ξ γ u (energyStop u k)) :
    LocalLine W μ T ξ γ u := by
  filter_upwards [ae_all_iff.mpr ha] with p hp
  intro hs
  obtain ⟨H,hh,he⟩ := ray_source T ξ γ hu p
  choose Y hy hw using fun k => hp k hs
  have hm (k : ℕ) : MemLp (clip (energyStop u k) (zeroExtendField H)) 2 (planeNoise P) := by
    rw [he,clip_ray]
    exact reads_L2 (hy k)
  have hl := local_of_clips hu hi hh hm
  refine ⟨H,hh,hl,EventuallyEq.of_eq he,?_⟩
  have hY (k : ℕ) : ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ energyStop u k ω →
      localIntegral W hh hl p.1.toNNReal ω = Y k ω := by
    have hx : LocalRead W p.1.toNNReal (localIntegral W hh hl p.1.toNNReal) (zeroExtendField H) :=
      ⟨_,hh,hl,EventuallyEq.rfl,EventuallyEq.rfl⟩
    obtain ⟨Z,hz,ha'⟩ := clip_read hx (by rw [he]; exact ray_causal _ _ _ _ _)
      (hu.isStoppingTime_energyStop k) (hm k)
    rw [he,clip_ray] at hz
    filter_upwards [ha',reads_unique hz (hy k)] with ω hw' he'
    exact fun h => (hw' h).trans he'
  filter_upwards [ae_all_iff.mpr hw,ae_all_iff.mpr hY,(hi.isLocalizingSequence hu).tendsto_top]
    with ω hw' hY' ht
  obtain ⟨k,hk⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top p.1.toNNReal))).exists
  exact (hw' k hk.le).trans (hY' k hk.le).symm

end Unified.Theory12
