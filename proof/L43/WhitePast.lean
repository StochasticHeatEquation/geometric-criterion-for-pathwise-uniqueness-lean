import L43.WhiteMass

/-! Removing the entire batch at a stopping time and all later insertions
does not change the predictable field before the cut. At a prescribed
endpoint, the update includes exactly the whole simultaneous batch. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open OrderChain.StabilityB.Picard

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem before (hO : ValidDomain O) (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) (ω : Ω) (p : Plane)
    (hp : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω) :
    white_start hO ξ B ω p = white_start hO ξ (strictPastInserts B hτ) ω p := by
  unfold white_start Spread.raw
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Spread.early_eval,strictPastInserts]
  refine ite_congr rfl (fun hi => ?_) (fun _ => rfl)
  rw [indicator_of_mem (show ω ∈ {w | B.time i w < τ w} from hi.trans_le hp)]

theorem strict_local {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hx : Measurable[F 0] ξ)
    (hu : equation W T hO ξ B c u)
    (hv : equation W T hO ξ (strictPastInserts B hτ) c v) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      slice (onD (spatialDomain O) u) ω p = slice (onD (spatialDomain O) v) ω p := by
  let σ := fun ω => (min (T : WithTop ℝ≥0) (τ ω)).untop
    ((min_le_left _ _).trans_lt (WithTop.coe_lt_top T)).ne
  have hσ (ω) : liftTime σ ω = min (T : WithTop ℝ≥0) (τ ω) := WithTop.coe_untop _ _
  have hs : IsStoppingTime F (liftTime σ) := by
    rw [funext hσ]
    exact (isStoppingTime_const F T).min hτ
  have ht : ∀ᵐ ω ∂P, σ ω ≤ T := ae_of_all _ fun ω =>
    WithTop.coe_le_coe.mp ((hσ ω).le.trans (min_le_left ..))
  let H := fun (I : Inserts F n) => Spread.base hO (prepend ξ hx I)
  have hh (I : Inserts F n) (ω : Ω) :
      slice (H I) ω =ᵐ[Clock.spaceTime T] white_start hO ξ I ω := by
    have h : slice (Spread.base hO (prepend ξ hx I)) ω =ᵐ[Clock.spaceTime T] Spread.raw hO (prepend ξ hx I) ω :=
      Spread.at_positive T
    exact h.mono fun _ e => e.trans (prepend_raw hO hx I _ _)
  let J := strictPastInserts B hτ
  have he : Change P T (spatialDomain O) (white_start hO ξ B) (white_start hO ξ J)
      (H B - H J) := by
    filter_upwards with ω
    exact (ae_mono (strip_le T _) (((hh B ω).sub (hh J ω)).symm))
  have hz : SameUpTo P T σ (H B - H J) 0 := by
    filter_upwards with ω
    filter_upwards [hh B ω,hh J ω] with p hb hj hp
    change slice (H B) ω p - slice (H J) ω p = 0
    rw [hb,hj,sub_eq_zero]
    exact before hO ξ B hτ ω p ((WithTop.coe_le_coe.mpr hp).trans
      ((hσ ω).le.trans (min_le_right ..)))
  have h := driven_local (WalshLine.integral W T) (WalshLine.spec W T).adapt
    (spatialDomain_meas O) (restrict_multiplier O pc hL hc) hs ht hu hv he
    ((Spread.base_mem hO T _ P).sub (Spread.base_mem hO T _ P)) hz
  filter_upwards [h] with ω hw
  filter_upwards [hw,horizon T] with p hp ht' hτ'
  apply hp
  apply WithTop.coe_le_coe.mp
  exact (le_min (WithTop.coe_le_coe.mpr ht') hτ').trans (hσ ω).ge

theorem post_noise (ht : t ≤ T) (hs : SupportedAt P O B t)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hx : Measurable[F 0] ξ)
    (hu : equation W T hO ξ B c u) (hX : states W T hO ξ B c u X)
    (hv : equation W T hO ξ (strictPastInserts B (isStoppingTime_const F t)) c v)
    (hY : states W T hO ξ (strictPastInserts B (isStoppingTime_const F t)) c v Y) :
    X t =ᵐ[P] fun ω => Y t ω + impulseAt B ω t := by
  have hp := strict_local (isStoppingTime_const F t) pc hL hc hx hu hv
  have he : SameUpTo P T (fun _ => t) (onD (spatialDomain O) u) (onD (spatialDomain O) v) :=
    hp.mono fun _ hw => hw.mono fun _ e h => e (WithTop.coe_le_coe.mpr h)
  apply probe_agreement
  intro i
  let φ := Resolve.probe i
  have hφ : BTest φ := ⟨φ.continuous.measurable,_,φ.norm_coe_le_norm⟩
  have hn := same_noise (WalshLine.integral W T) (WalshLine.spec W T).adapt hO
    (restrict_multiplier O pc hL hc) hu.1 hv.1 ht hφ he
  filter_upwards [hX.2 t ht φ hφ,hY.2 t ht φ hφ,hs,hn] with ω h1 h2 hs' he'
  have h3 := strict_past_read (T:=T) O ξ B t ω hs' φ φ.continuous.measurable _
    φ.norm_coe_le_norm
  have hi (μ : FiniteMeasure ℝ) : Integrable φ μ.toMeasure :=
    (integrable_const _).mono' φ.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ φ.norm_coe_le_norm)
  have h4 : evaluate (fun x => Y t x + impulseAt B x t) φ ω =
      evaluate (Y t) φ ω + ∫ x, φ x ∂(impulseAt B ω t).toMeasure := by
    simp only [evaluate,Unified.Gaussian.pair,FiniteMeasure.toMeasure_add]
    exact integral_add_measure (hi _) (hi _)
  simp only [table_read,reading,Pi.add_apply,insertStart] at h1 h2
  simp only [givenStart,givenValue,Pi.add_apply] at h3
  rw [h4,h1,h2,h3,he',add_right_comm]

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.strict_local
#print axioms Unified.Theory11.White43.post_noise
