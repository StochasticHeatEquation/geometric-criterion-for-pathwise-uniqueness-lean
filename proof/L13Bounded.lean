import L13DriftMeas

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

variable {u : ℕ → ℝ≥0} {U : Set ℝ} {n : ℕ}
  {c : ℝ≥0 → Fin R.width → Time P}


open OrderChain.Spatial (heat_contract heat_meas)
variable {f : ℝ → H}

lemma drift_bound (hD : ValidDomain D) (hg : Density P T g)
    (hw : PredictableField F w) (he : SourceRep P T g w)
    (hσ : IsStoppingTime F (liftTime σ)) (h : ∀ ω, liftTime σ ω ≤ energyStop w n ω)
    (ht : t ≤ T) :
    ∀ᵐ ω ∂P, ‖drift hD 0 t (capped σ g ω)‖ ≤ (T:ℝ) + (n:ℝ) := by
  filter_upwards [capped_mem σ hg,he] with ω hg' he'
  let q := fun r => (charge (stopField (liftTime σ) w) (r,ω)).toReal
  have hi : Integrable q ∧ ∫ r, q r ≤ (n:ℝ) := charge_path hw hσ h ω
  have hb : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) (T:ℝ)) := integrable_const _
  rw [drift_active hD _ ht]
  apply le_trans (norm_integral_le_integral_norm _)
  have hj : IntegrableOn (activeDrift hD t (capped σ g ω)) (Ioc (0:ℝ) (T:ℝ)) := by
    exact (Regular.mem (T:=T) hg' hD 0 T le_rfl t).indicator measurableSet_Ioc
  apply le_trans (integral_mono_ae (Integrable.norm hj)
    (Integrable.add hb (hi.1.integrableOn (s:=Ioc (0:ℝ) (T:ℝ)))) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add hb hi.1.integrableOn,setIntegral_const,smul_eq_mul,mul_one,
      Real.volume_real_Ioc,sub_zero,max_eq_left T.coe_nonneg]
    exact add_le_add le_rfl ((setIntegral_le_integral hi.1
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).trans hi.2)
  filter_upwards [he',ae_restrict_mem measurableSet_Ioc] with r hr ha
  change ‖activeDrift hD t (capped σ g ω) r‖ ≤ 1 + q r
  by_cases hr' : r ∈ Ioc (0:ℝ) (t:ℝ)
  · rw [activeDrift,indicator_of_mem hr']
    apply (heat_contract _ _ _ _).trans
    unfold q
    rw [charge_capped (σ:=σ) ha.1 hr]
    nlinarith [sq_nonneg (‖capped σ g ω r‖-1)]
  rw [activeDrift,indicator_of_notMem hr',norm_zero]
  exact add_nonneg zero_le_one ENNReal.toReal_nonneg

def MeanContinuous (P : Measure Ω) (T : ℝ≥0) (X : ℝ≥0 → Ω → H) :=
  ∃ f : ℝ≥0 → Random P, (∀ t, t ≤ T → ⇑(f t) =ᵐ[P] X t) ∧ ContinuousOn f (Icc 0 T)

lemma bounded_continuous {C : ℝ} (hm : ∀ t, t ≤ T → Measurable[F t] (X t))
    (hb : ∀ t, t ≤ T → ∀ᵐ ω ∂P, ‖X t ω‖ ≤ C)
    (hc : ∀ t, t ≤ T → ∀ u : ℕ → ℝ≥0, (∀ n, u n ≤ T) → Tendsto u atTop (𝓝 t) →
      ∀ᵐ ω ∂P, Tendsto (fun n => X (u n) ω) atTop (𝓝 (X t ω))) : MeanContinuous P T X := by
  have he (t : ℝ≥0) : ∃ f : Random P, t ≤ T → ⇑f =ᵐ[P] X t := by
    by_cases ht : t ≤ T
    · have h : Measurable (X t) := (hm _ ht).mono (F.le t) le_rfl
      have hx : MemLp (X t) 2 P := MemLp.of_bound h.aestronglyMeasurable C (hb _ ht)
      exact ⟨_,fun _ => hx.coeFn_toLp⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose f hf using he
  refine ⟨f,hf,continuous_of_limit f fun t ht u hu hl => ?_⟩
  have hv (s) (hs : s ≤ T) : ∀ᵐ ω ∂P, ‖f s ω‖ ^ 2 ≤ C ^ 2 := by
    filter_upwards [hf s hs,hb s hs] with ω h h'
    rw [h]
    exact pow_le_pow_left₀ (norm_nonneg _) h' 2
  apply sq_limit (integrable_const (C^2)) (fun n => hv _ (hu n)) (hv _ ht)
  filter_upwards [hf t ht,ae_all_iff.mpr fun n => hf _ (hu n),hc t ht u hu hl] with ω h hh ht'
  rw [h]
  exact ht'.congr' (Eventually.of_forall fun n => (hh n).symm)

lemma begin_meas {x : Ω → H} (hσ : IsStoppingTime F (liftTime σ)) (hx : Measurable[F 0] x) :
    Measurable[F 0] (beginAt σ x) := by
  have hh : MeasurableSet[F 0] {ω | 0 < σ ω} := by
    simpa only [liftTime,WithTop.coe_lt_coe] using hσ.measurableSet_gt 0
  letI : MeasurableSpace Ω := F 0
  exact Measurable.ite hh hx measurable_const

def initTerm (hD : ValidDomain D) (x : Ω → H) (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :=
  op hD 0 t (beginAt σ x ω)

lemma init_meas {x : Ω → H} (hD : ValidDomain D)
    (hσ : IsStoppingTime F (liftTime σ)) (hx : Measurable[F 0] x) (t : ℝ≥0) :
    Measurable[F t] (initTerm hD x σ t) := by
  have h := (begin_meas hσ hx).mono (F.mono (show (0:ℝ≥0) ≤ t from bot_le)) le_rfl
  letI : MeasurableSpace Ω := F t
  exact (op hD 0 t).continuous.measurable.comp h

lemma init_cont {x : Ω → H} (hD : ValidDomain D)
    (hσ : IsStoppingTime F (liftTime σ)) (hx : Measurable[F 0] x)
    (hs : ∀ᵐ ω ∂P, mask D (x ω) = x ω)
    (h : ∀ ω, 0 < σ ω → ‖x ω‖ ≤ n) :
    MeanContinuous P T (initTerm hD x σ) := by
  apply bounded_continuous (C:=(n:ℝ)) (fun t _ => init_meas hD hσ hx t)
  · intro t ht
    filter_upwards with ω
    apply (heat_contract _ _ _ _).trans
    unfold beginAt
    split
    · exact h _ ‹_›
    rw [norm_zero]
    exact Nat.cast_nonneg _
  intro t ht u hu hl
  filter_upwards [hs] with ω hω
  have hh : mask D (beginAt σ x ω) = beginAt σ x ω := by
    unfold beginAt
    split
    · exact hω
    exact map_zero _
  exact time_limit hD _ bot_le (Or.inr hh) hl (Eventually.of_forall fun _ => bot_le)

lemma drift_cont (hD : ValidDomain D) (hg : Density P T g)
    (hw : PredictableField F w) (he : SourceRep P T g w)
    (hσ : IsStoppingTime F (liftTime σ)) (h : ∀ ω, liftTime σ ω ≤ energyStop w n ω) :
    MeanContinuous P T (fun t ω => drift hD 0 t (capped σ g ω)) := by
  refine bounded_continuous (fun t ht =>
    drift_meas hD (hw.stopField hσ) (he.stopped σ) bot_le ht)
      (fun t ht => drift_bound hD hg hw he hσ h ht) ?_
  intro t ht u hu hl
  filter_upwards [capped_mem σ hg] with ω hh
  exact drift_limit hh hD ht hu hl

lemma MeanContinuous.add (hx : MeanContinuous P T X) (hy : MeanContinuous P T Y) :
    MeanContinuous P T (fun t ω => X t ω + Y t ω) := by
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨y,hy,hy'⟩ := hy
  refine ⟨fun t => x t + y t,?_,hx'.add hy'⟩
  intro t ht
  filter_upwards [hx t ht,hy t ht,Lp.coeFn_add (x t) (y t)] with ω h h' h''
  rw [h'',Pi.add_apply,h,h']

end AnyRank.Caps
#print axioms AnyRank.Caps.drift_cont
#print axioms AnyRank.Caps.init_cont
