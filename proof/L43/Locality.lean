import L43.Operator
import Unified.Local20.CapPhysical

/-! Arbitrary data and no moment assumptions. Use B115's actual stopping
identity on each rational substrip and stop the difference clock before
applying the contraction. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}

variable {G' : Ω → ℝ × ℝ → ℝ} {σ : Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0}

include hc in
omit [IsProbabilityMeasure P] in
theorem stop_energy (B : Integral P F T)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hf : FieldL2 P F T u) (hg : FieldL2 P F T v)
    (hu' : AtTime B A c u G) (hv' : AtTime B A c v G')
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ σ ω → G ω p = G' ω p)
    (η : ℝ) :
    energy P T η (diffAt σ u v) ≤ energy P T η (Past.field B A c (diffAt σ u v)) := by
  have hr := rational_strip ht (projected B A hc hf hg hs)
  have hz := Past.field_eq B A c _ hc (hf.stopped hg hs)
  apply lintegral_mono_ae
  filter_upwards [hu',hv',he,hr,hz] with ω h1 h2 h3 h4 h5
  apply lintegral_mono_ae
  filter_upwards [h1,h2,h3,h4,h5] with p h6 h7 h8 h9 h10
  have e : slice (diffAt σ u v) ω p =
      if p.1.toNNReal ≤ σ ω then slice u ω p - slice v ω p else 0 := by
    simp only [slice,diffAt,liftTime,WithTop.coe_le_coe,Pi.sub_apply]
  by_cases hp : p.1.toNNReal ≤ σ ω
  · rw [e,ite_eq_left hp,h6,h7,h8 hp,add_sub_add_left_eq_sub,h9 hp,h10]
  · simp [e,hp]

include hc in
theorem stop_fields [F.IsRightContinuous] (B : Integral P F T)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hf : FieldL2 P F T u) (hg : FieldL2 P F T v)
    (hu' : AtTime B A c u G) (hv' : AtTime B A c v G')
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ σ ω → G ω p = G' ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p := by
  have g := hf.sub hg
  obtain ⟨η,hη,hq⟩ := LinearInputs16.Unique.cutoff_level B.a L 0
  simp only [mul_zero,zero_div,add_zero] at hq
  have hs0 (n : ℕ) : ∀ᵐ ω ∂P,
      slice (diffAt (LinearInputs16.Unique.cut σ (u-v) n) u v) ω =ᵐ[Clock.spaceTime T] 0 := by
    let ρ := LinearInputs16.Unique.cut σ (u-v) n
    have hρ := LinearInputs16.Unique.cut_stop hs g.pred n
    have hle : ∀ ω, ρ ω ≤ σ ω := LinearInputs16.Unique.cut_le σ (u-v) n
    have ht' := ht.mono fun ω h => (hle ω).trans h
    have hh := hf.stopped hg hρ
    have hf' := LinearInputs16.Unique.cut_bound (P := P) (T := T) σ n hh.pred hη
    have h := stop_energy A hc B hρ ht' hf hg hu' hv'
      (he.mono fun ω hw => hw.mono fun _ hp h => hp (h.trans (hle ω))) η
    have hn : normη P T η (diffAt ρ u v) = 0 :=
      LinearInputs16.Unique.force_zero (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf') hq
        ((ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)).trans
          (noise_norm B A hc hh hη hf'))
    have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
    rw [norm_eq hh.pred,eLpNorm_eq_zero_iff two_ne_zero] at hn
    filter_upwards [Measure.ae_ae_eq_curry_of_prod hn] with ω hw
    filter_upwards [hw] with p hp
    exact (mul_eq_zero.mp hp).resolve_left (wp _ _).ne'
  filter_upwards [ae_all_iff.mpr hs0,LinearInputs16.Unique.cut_cover g ht] with ω hw hn
  obtain ⟨n,h⟩ := hn
  filter_upwards [hw n] with p hp ht'
  simp only [slice,diffAt,liftTime,h,WithTop.coe_le_coe,ite_eq_left ht',Pi.sub_apply,
    Pi.zero_apply,sub_eq_zero] at hp
  exact hp

def boundedStop (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (τ ω) (T : WithTop ℝ≥0)).untop ((min_le_right _ _).trans_lt (WithTop.coe_lt_top T)).ne

omit m in
theorem bounded_eq (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    liftTime (boundedStop τ T) ω = min (τ ω) (T : WithTop ℝ≥0) :=
  WithTop.coe_untop _ _

theorem bounded_stop (hs : IsStoppingTime F τ) (T : ℝ≥0) :
    IsStoppingTime F (liftTime (boundedStop τ T)) := by
  rw [funext (bounded_eq τ T)]
  exact hs.min_const T

variable [F.IsComplete P] [F.IsRightContinuous] {δ : ℝ}

omit m in
theorem to_box {ω : Ω} (h : ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
    slice u ω p = slice v ω p) :
    ∀ᵐ q ∂box T univ, (q.1 : WithTop ℝ≥0) ≤ τ ω → u q.1 ω q.2 = v q.1 ω q.2 := by
  rw [← Local20.Cap.map_box,Local20.Cap.embedding.ae_map_iff] at h
  filter_upwards [h] with q hq
  change ((q.1 : ℝ).toNNReal : WithTop ℝ≥0) ≤ τ ω → u (q.1 : ℝ).toNNReal ω q.2 = v (q.1 : ℝ).toNNReal ω q.2 at hq
  simpa only [Real.toNNReal_coe] using hq

include hu hb hm hc in
theorem stopped_locality (hd : 0 ≤ δ)
    (hs : IsStoppingTime F τ)
    (hp : PredictableField F u) (hq : PredictableField F v)
    (hu' : Square P T univ u) (hv' : Square P T univ v)
    (hx : BandEquation D A T U δ M c u G) (hy : BandEquation D A T U δ M c v G')
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω → G ω p = G' ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂box T univ, (q.1 : WithTop ℝ≥0) ≤ τ ω → u q.1 ω q.2 = v q.1 ω q.2 := by
  let σ := boundedStop τ T
  have ht : ∀ᵐ ω ∂P, σ ω ≤ T :=
    ae_of_all _ fun ω => WithTop.coe_le_coe.mp ((bounded_eq τ T ω).le.trans (min_le_right ..))
  have hle (ω : Ω) : liftTime σ ω ≤ τ ω := (bounded_eq τ T ω).le.trans (min_le_left ..)
  have hf : FieldL2 P F T u := ⟨hp,of_square (show Pred F u from hp) hu'⟩
  have hg : FieldL2 P F T v := ⟨hq,of_square (show Pred F v from hq) hv'⟩
  have h := stop_fields A hc (op D hu hb hm hd T) (bounded_stop hs T) ht hf hg
    (at_time D hu hb hm A hc hd hf hx) (at_time D hu hb hm A hc hd hg hy)
    (he.mono fun ω hw => hw.mono fun _ h h' => h ((WithTop.coe_le_coe.mpr h').trans (hle ω)))
  filter_upwards [h] with ω hw
  apply to_box
  rw [spaceTime_eq] at hw ⊢
  filter_upwards [hw,ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp ht'
  intro hτ
  apply hp
  apply WithTop.coe_le_coe.mp
  change _ ≤ liftTime (boundedStop τ T) ω
  rw [bounded_eq]
  exact le_min hτ (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht'.2))

open Classical in
def eventTime (E : Set Ω) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :=
  if ω ∈ E then τ ω else 0

omit [F.IsRightContinuous] in
theorem eventTime_stop {E : Set Ω} (hE : MeasurableSet[F 0] E) (hs : IsStoppingTime F τ) :
    IsStoppingTime F (eventTime E τ) := by
  classical
  intro t
  have he : {ω | eventTime E τ ω ≤ (t : WithTop ℝ≥0)} = Eᶜ ∪ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    by_cases h : ω ∈ E
    · simp [eventTime,h]
    · simp [eventTime,h]
      exact bot_le
  rw [he]
  exact (F.mono (show (0:ℝ≥0) ≤ t from bot_le) _ hE.compl).union (hs t)

include hu hb hm hc in
theorem killed_band_stopped_locality (hd : 0 ≤ δ)
    {E : Set Ω} (hE : MeasurableSet[F 0] E) (hs : IsStoppingTime F τ)
    (hp : PredictableField F u) (hq : PredictableField F v)
    (hu' : Square P T univ u) (hv' : Square P T univ v)
    (hx : BandEquation D A T U δ M c u G) (hy : BandEquation D A T U δ M c v G')
    (he : ∀ᵐ ω ∂P, ω ∈ E → ∀ᵐ p ∂Clock.spaceTime T,
      (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω → G ω p = G' ω p) :
    ∀ᵐ ω ∂P, ω ∈ E → ∀ᵐ q ∂box T univ, (q.1 : WithTop ℝ≥0) ≤ τ ω →
      u q.1 ω q.2 = v q.1 ω q.2 := by
  classical
  have h := stopped_locality D hu hb hm A hc hd (eventTime_stop hE hs) hp hq hu' hv' hx hy
  have hh : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ eventTime E τ ω →
      G ω p = G' ω p := by
    filter_upwards [he] with ω hw
    by_cases h : ω ∈ E
    · simpa only [eventTime,ite_eq_left h] using hw h
    rw [spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    rw [eventTime,ite_eq_right h]
    intro hz
    exact False.elim ((not_le.mpr (Real.toNNReal_pos.mpr hp.1)) (WithTop.coe_le_coe.mp hz))
  filter_upwards [h hh] with ω hw hω
  simpa only [eventTime,ite_eq_left hω] using hw

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.killed_band_stopped_locality
