import Unified.LinearInputs16.AnalyticEntry
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16
open Unified.Theory10 Unified.Conv Unified.Couple.Lip Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C : ℝ} {A : Heat}

theorem drift_sub_plain (hc : Multiplier F D c C) (hu : PredictableField F u)
    (hv : PredictableField F v) (ω : Ω) (hm : MemLp (slice u ω) 2 (Clock.spaceTime T))
    (hn : MemLp (slice v ω) 2 (Clock.spaceTime T)) (p : ℝ×ℝ) (ht : p.1.toNNReal ≤ T) :
    Group16Stop.drift A c (u-v) ω p = Group16Stop.drift A c u ω p - Group16Stop.drift A c v ω p := by
  unfold Group16Stop.drift
  rw [← integral_sub (drift_integrable A hc hu ω hm p ht) (drift_integrable A hc hv ω hn p ht)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [slice,Pi.sub_apply,mul_sub]

theorem K_sub_ae (B : Integral P F T) (ha : ScalarAdapted B) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hu : FieldL2 P F T u) (hv : FieldL2 P F T v) :
    ∀ᵐ ω ∂P, slice (K B R b c (u-v)) ω =ᵐ[Clock.spaceTime T]
      slice (K B R b c u - K B R b c v) ω := by
  have he := B.sub _ _ (hu.drive_input A hb) (hv.drive_input A hb)
  rw [← drive_sub A T b u v] at he
  filter_upwards [(maps B ha R hb hc hu).2,(maps B ha R hb hc hv).2,
    (maps B ha R hb hc (hu.sub hv)).2,he,hu.mem,hv.mem] with ω h1 h2 h3 hw hm hn
  have hLp := Lp.coeFn_sub (B.vector (drive A T b u) T ω) (B.vector (drive A T b v) T ω)
  rw [← hw] at hLp
  have htime : ∀ᵐ p : ℝ×ℝ ∂Clock.spaceTime T, p.1.toNNReal ≤ T := by
    rw [spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p ht
    exact Real.toNNReal_le_iff_le_coe.mpr ht.2
  filter_upwards [h1,h2,h3,hLp.filter_mono (ae_mono (time_le T)),htime] with p hp1 hp2 hp3 hpL ht'
  change slice (K B R b c (u-v)) ω p = slice (K B R b c u) ω p - slice (K B R b c v) ω p
  rw [hp1,hp2,hp3,value,value,value,drift_sub_plain hc hu.pred hv.pred ω hm hn p ht']
  rw [hpL]
  simp only [Pi.sub_apply]
  ring

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.K_sub_ae
