import Unified.LinearInputs16.Main
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C η : ℝ} {A : Heat}

/-- Zero extension of the output rather than a restriction of the noise. -/
def onD (D : Set ℝ) (u : ScalarField Ω) : ScalarField Ω :=
  fun t ω => D.indicator (u t ω)

lemma domain_pred (hD : MeasurableSet D) (hu : PredictableField F u) :
    PredictableField F (onD D u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  exact h.indicator (measurable_snd hD)

lemma domain_energy (P : Measure Ω) (T : ℝ≥0) (η : ℝ) (D : Set ℝ) (u : ScalarField Ω) :
    energy P T η (onD D u) ≤ energy P T η u := by
  apply lintegral_mono
  intro ω
  apply lintegral_mono
  intro p
  by_cases hp : p.2 ∈ D
  · simp only [slice,onD,indicator_of_mem hp,le_refl]
  · simp only [slice,onD,indicator_of_notMem hp,mul_zero,eNorm_zero,
      zero_pow (by decide : 2 ≠ 0),zero_le]

lemma domain_cost (T : ℝ≥0) (hD : MeasurableSet D) (η : ℝ) (u : ScalarField Ω) (ω : Ω) :
    cost T η (slice (onD D u) ω) = ∫⁻ p, ‖w (η/2) p * slice u ω p‖ₑ ^ 2 ∂strip T D := by
  have he : strip T D = (Clock.spaceTime T).restrict (Prod.snd ⁻¹' D) := by
    rw [strip,spaceTime_eq,Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.prod_restrict,
      Measure.restrict_restrict (measurable_snd hD), Measure.volume_eq_prod ℝ ℝ]
    congr 1
    ext z
    simp [and_comm]
  rw [he,← lintegral_indicator (measurable_snd hD)]
  apply lintegral_congr
  intro p
  by_cases hp : p.2 ∈ D
  · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' D from hp)]
    simp only [slice,onD,indicator_of_mem hp]
  · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' D from hp)]
    simp only [slice,onD,indicator_of_notMem hp,mul_zero,eNorm_zero,zero_pow (by decide : 2 ≠ 0)]

lemma domain_maps (hD : MeasurableSet D) (hu : FieldL2 P F T u) :
    FieldL2 P F T (onD D u) := by
  have hp := domain_pred hD hu.pred
  refine ⟨hp,?_⟩
  filter_upwards [hu.mem] with ω h
  refine h.mono (slice_meas (show Tail.Pred F _ from hp) ω).aestronglyMeasurable ?_
  filter_upwards with p
  by_cases h : p.2 ∈ D
  · simp only [slice,onD,indicator_of_mem h,le_refl]
  · simp only [slice,onD,indicator_of_notMem h,norm_zero,norm_nonneg]

theorem linear_on_domain [SFinite P] (B : Integral P F T) (ha : ScalarAdapted B) (R : Rows A)
    (hD : MeasurableSet D) (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hu : FieldL2 P F T u) :
    let v := onD D u
    let y := onD D (K B R b c v)
    FieldL2 P F T y ∧
    (∀ᵐ ω ∂P, slice y ω =ᵐ[strip T D] value A c u (B.vector (drive A T b u) T) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η v ≠ ∞ →
      normη P T η y ≤ ENNReal.ofReal (noiseRate B.a L η + 2*C/η) * normη P T η v := by
  intro v y
  have hm (d : ScalarField Ω) (C : ℝ) (hd : Multiplier F D d C) (s ω z) :
      d s ω z * v s ω z = d s ω z * u s ω z := by
    by_cases h : z ∈ D
    · rw [show v s ω z = u s ω z from indicator_of_mem h _]
    · rw [hd.supp s ω z h,zero_mul,zero_mul]
  have he : drive A T b v = drive A T b u := by
    funext s ω z
    simp only [drive,hm b L hb]
  have hd : drift A c v = drift A c u := by
    funext ω p
    simp only [Unified.Group16Stop.drift,Unified.Couple.Lip.slice,hm c C hc]
  obtain ⟨h1,h2,h3⟩ := linear_mild_inputs B ha R hb hc (domain_maps hD hu)
  refine ⟨domain_maps hD h1,?_,?_⟩
  · filter_upwards [h2] with ω hω
    have hs : ∀ᵐ p ∂strip T D, p.2 ∈ D := by
      rw [strip,Measure.prod_restrict]
      exact (ae_restrict_mem (measurableSet_Ioo.prod hD)).mono fun _ h => h.2
    filter_upwards [hω.filter_mono (ae_mono (strip_le T D)),hs] with p hp h
    change slice (K B R b c v) ω p = value A c v (B.vector (drive A T b v) T) ω p at hp
    rw [value,hd,he] at hp
    change D.indicator (K B R b c v p.1.toNNReal ω) p.2 = _
    rw [indicator_of_mem h]
    exact hp
  · intro η hη hf
    exact (ENNReal.rpow_le_rpow (domain_energy P T η D _) (by norm_num : (0:ℝ) ≤ 1/2)).trans (h3 η hη hf)

end Unified.LinearInputs16

