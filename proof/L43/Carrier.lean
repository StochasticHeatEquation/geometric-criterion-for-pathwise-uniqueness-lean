import L43.Operator
import Mathlib.Topology.MetricSpace.Contracting

/-! Closed predictable subspace for the actual horizon and discount. -/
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

variable {η : ℝ}

abbrev WeightedLp (P : Measure Ω) (T : ℝ≥0) :=
  Lp ℝ 2 (P.prod (Clock.spaceTime T))

def carrier (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (η : ℝ) :
    Set (WeightedLp P T) :=
  {Y | ∃ u : ScalarField Ω, PredictableField F u ∧
    ⇑Y =ᵐ[P.prod (Clock.spaceTime T)] scaled η u}

theorem closed (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (η : ℝ) :
    IsClosed (carrier P F T η) := by
  apply isClosed_of_closure_subset
  intro Y hY
  obtain ⟨W,hW,ht⟩ := mem_closure_iff_seq_limit.mp hY
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have h (j : ℕ) : ∃ u : ScalarField Ω, PredictableField F u ∧
      ⇑(W (k j)) =ᵐ[P.prod (Clock.spaceTime T)] scaled η u := hW (k j)
  choose X hp he using h
  let V : ScalarField Ω := fun s ω y => limUnder atTop (fun n => X n s ω y)
  refine ⟨V,?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm (j : ℕ) : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => X j q.1.1 q.1.2 q.2) := hp j
    exact (StronglyMeasurable.limUnder (l := atTop) (fun j => (hm j).stronglyMeasurable)).measurable
  · filter_upwards [hk,ae_all_iff.mpr he] with z hz heq
    have h0 := (wp (η/2) z.2).ne'
    have hx : Tendsto (fun j => slice (X j) z.1 z.2) atTop (𝓝 (Y z / w (η/2) z.2)) := by
      refine (hz.div_const _).congr' (Eventually.of_forall fun j => ?_)
      rw [heq j,scaled,mul_div_cancel_left₀ _ h0]
    change Y z = w (η/2) z.2 * limUnder atTop (fun n => slice (X n) z.1 z.2)
    rw [hx.limUnder_eq,mul_div_cancel₀ _ h0]

theorem zero_mem (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (η : ℝ) :
    0 ∈ carrier P F T η := by
  refine ⟨0,measurable_const,?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (P.prod (Clock.spaceTime T))] with z h
  exact h.trans (by simp [scaled,slice])

theorem rep_norm {X : WeightedLp P T} (hp : PredictableField F u)
    (h : ⇑X =ᵐ[P.prod (Clock.spaceTime T)] scaled η u) :
    ‖X‖ₑ = normη P T η u := by
  rw [Lp.eNorm_def,eLpNorm_congr_ae h,norm_eq hp]

omit [IsProbabilityMeasure P] in
theorem rep_sub {X Y : WeightedLp P T}
    (hx : ⇑X =ᵐ[P.prod (Clock.spaceTime T)] scaled η u)
    (hy : ⇑Y =ᵐ[P.prod (Clock.spaceTime T)] scaled η v) :
    ⇑(X-Y) =ᵐ[P.prod (Clock.spaceTime T)] scaled η (u-v) := by
  filter_upwards [Lp.coeFn_sub X Y,hx,hy] with z h hx hy
  rw [h,Pi.sub_apply,hx,hy]
  simp only [scaled,slice,Pi.sub_apply,mul_sub]

theorem norm_square (P : Measure Ω) (T : ℝ≥0) (η : ℝ) (u : ScalarField Ω) :
    normη P T η u ^ 2 = energy P T η u := by
  rw [normη,← ENNReal.rpow_mul_natCast,show (1/(2:ℝ)) * (↑(2:ℕ):ℝ) = 1 by norm_num,
    ENNReal.rpow_one]

theorem rep_finite {X : WeightedLp P T} (hp : PredictableField F u)
    (h : ⇑X =ᵐ[P.prod (Clock.spaceTime T)] scaled η u) :
    energy P T η u ≠ ∞ := by
  rw [← norm_square,← rep_norm hp h]
  finiteness

theorem rep_exists (hp : PredictableField F u) (hf : energy P T η u ≠ ∞) :
    ∃ X : WeightedLp P T, ⇑X =ᵐ[P.prod (Clock.spaceTime T)] scaled η u := by
  have hx : MemLp (scaled η u) 2 (P.prod (Clock.spaceTime T)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,← norm_eq hp]
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)
  exact ⟨hx.toLp _,hx.coeFn_toLp⟩

omit [IsProbabilityMeasure P] in
theorem energy_field (hp : PredictableField F u) (hη : 0 < η) (hf : energy P T η u ≠ ∞) :
    FieldL2 P F T u := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hm : Measurable (scaled η u) :=
    ((wm _).comp measurable_snd).mul (Tail.Pred.meas (H := u) hp)
  have hh : Measurable (fun ω => cost T η (slice u ω)) :=
    (hm.eNorm.pow_const (2 : ℕ)).lintegral_prod_right'
  refine ⟨hp,?_⟩
  filter_upwards [ae_lt_top hh hf] with ω hw
  exact cost_mem (slice_meas (show Pred F u from hp) ω) hw.ne hη

omit [IsProbabilityMeasure P] in
theorem sub_rep {X Y : WeightedLp P T}
    (hx : ⇑X =ᵐ[P.prod (Clock.spaceTime T)] scaled η u)
    (hy : ⇑Y =ᵐ[P.prod (Clock.spaceTime T)] scaled η v)
    (he : X = Y) : ∀ᵐ ω ∂P, slice u ω =ᵐ[Clock.spaceTime T] slice v ω := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  subst Y
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (hx.symm.trans hy)] with ω hw
  filter_upwards [hw] with p hp
  exact mul_left_cancel₀ (wp (η/2) p).ne' hp

end Unified.Theory11.BandClosure
