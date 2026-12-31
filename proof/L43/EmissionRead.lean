import L43.Emit

/-! At a deterministic time the L² forcing read is the integral against
the original adapted source. Keep simultaneous impulses in the same read. -/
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
set_option maxHeartbeats 450000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}

def mix (O : Option (ℝ × ℝ)) (t : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ)
    (B : Inserts F n) (q : Emission Ω) (f : ℝ → ℝ) :=
  sourceRead t (stableTest O t f) q + insertStart t (stableTest O t) ξ B f

omit [F.IsRightContinuous] in
theorem mix_known (O : Option (ℝ × ℝ)) (B : Inserts F n)
    (hx : Measurable[F 0] ξ) (hq : Density F P T q) (ht : t ≤ T) :
    KnownRead P F t (mix O t ξ B q) := by
  have H := known_insert (P:=P) (kernel O t) B t hx
  constructor
  · rintro f ⟨hf,M,hM⟩
    have hk := stable_test_bound O t hf hM
    exact (source_meas ht hq hk.1 hk.2).add (H.1 f ⟨hf,M,hM⟩)
  filter_upwards [hq.mass,H.2] with ω hw hh
  exact ((kernel O t).integral (hw.mono_measure (box_mono ht univ))).plus hh

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem density_read (O : Option (ℝ × ℝ)) (hq : Density F P T q)
    (hs : SquareSource P T q) (ht : t ≤ T) (hf : BTest f) :
    densityIntegral O (rows q) t f =ᵐ[P] sourceRead t (stableTest O t f) q := by
  obtain ⟨hm,M,hM⟩ := hf
  have hk := stable_test_bound O t hm hM
  filter_upwards [rows_eq hq hs,plane_mass hq] with ω hw hi
  let H := fun p : Plane => stableTest O t f (p.1.toNNReal,p.2)
  have hH : Measurable H := hk.1.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let G := fun p => plane q ω p * H p
  have hG : Integrable G (Clock.spaceTime t) :=
    (hi.mono_measure (shorter ht)).mul_bdd hH.aestronglyMeasurable
      (ae_of_all _ fun _ => hk.2 _)
  have mG : Measurable G := (plane_meas hq ω).mul hH
  trans ∫ p, G p ∂Clock.spaceTime t
  · rw [Clock.spaceTime,integral_prod _ hG]
    unfold densityIntegral
    apply integral_congr_ae
    filter_upwards [ae_mono (OrderChain.StabilityB.time_le ht) hw] with s he
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  rw [← real_time_strip,integral_map
    (show Measurable (Prod.map NNReal.toReal (id : ℝ → ℝ)) from
      Unified.Local20.Cap.embedding.measurable).aemeasurable mG.aestronglyMeasurable]
  unfold sourceRead
  apply integral_congr_ae
  filter_upwards with z
  simp only [G,H,plane,Prod.map,id_eq,Real.toNNReal_coe]

def mixed_read (W : WhiteNoise P F) (T : ℝ≥0) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (q : Emission Ω) (c u : ScalarField Ω)
    (t : ℝ≥0) (f : ℝ → ℝ) :=
  reading (WalshLine.integral W T) hO (onD (spatialDomain O) c) u t
    (mix O t ξ B q) f

theorem actual_read (W : WhiteNoise P F) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (u : ScalarField Ω)
    (hb : Multiplier F (spatialDomain O) (onD (spatialDomain O) c) L)
    (hq : Density F P T q) (hs : SquareSource P T q) (ht : t ≤ T) (hf : BTest f) :
    physicalState (WalshLine.integral W T) O ξ (rows q) B (onD (spatialDomain O) c) u t f
      =ᵐ[P] mixed_read W T hO ξ B q c u t f := by
  rw [physicalState_read _ hO hb]
  filter_upwards [density_read O hq hs ht hf] with ω he
  simp only [OrderChain.StabilityB.reading,forcingState,mixed_read,reading,mix,Pi.add_apply,he]
  rfl

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.actual_read
