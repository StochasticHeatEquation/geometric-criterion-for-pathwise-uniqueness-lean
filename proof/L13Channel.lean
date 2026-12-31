import L13FiniteRank
import L13Elementary
import L13Cov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps.Channel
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


variable
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

variable {u : ℕ → ℝ≥0} {U : Set ℝ} {n : ℕ}
  {c : ℝ≥0 → Fin R.width → Time P}


structure Law (W : Driver P F R)
    (T : ℝ≥0) (hD : ValidDomain D) (g : Ω → ℝ → H) (b : ScalarField Ω)
    (X Z : ℝ≥0 → Ω → H) (σ : Ω → ℝ≥0) : Prop where
  start : Z 0 =ᵐ[P] beginAt σ (X 0)
  adapted : ∀ s, s ≤ T → Measurable[F s] (Z s)
  continuous : ∃ z : ℝ≥0 → Refinement.Random P,
    (∀ s, s ≤ T → ⇑(z s) =ᵐ[P] Z s) ∧ ContinuousOn z (Icc 0 T)
  agrees : ∀ t, 0 < t → t ≤ T → ∀ᵐ ω ∂P, t ≤ σ ω → Z t ω = X t ω
  increment : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
    ∃ c : Fin R.width → Time P, (∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P]
      Innovations.integrand R (domProof D hD) (stopField (liftTime σ) b) X s t i r) ∧
      Ito R W s t c
        (innovation (heat (domProof D hD) s t)
          (fun ω => OrderChain.Spatial.source (domProof D hD) (s:ℝ) (t:ℝ) (capped σ g ω)) (Z s) (Z t))

lemma Law.matching (u : Law W T hD g b X Z σ) (s t : ℝ≥0) (ht : t ≤ T)
    (i : Fin R.width) (r : ℝ) :
    Innovations.integrand R (domProof D hD) (stopField (liftTime σ) b) X s t i r =ᵐ[P]
      Innovations.integrand R (domProof D hD) (stopField (liftTime σ) b) Z s t i r := by
  by_cases hr : r ∈ Ioc (s:ℝ) (t:ℝ)
  · have hp := Real.toNNReal_pos.mpr (lt_of_le_of_lt s.coe_nonneg hr.1)
    have hd := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    filter_upwards [u.agrees _ hp hd] with ω hw
    by_cases hk : r.toNNReal ≤ σ ω
    · simp only [Innovations.integrand,hw hk]
    have hn : ¬(0 < r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω) :=
      fun a => hk (WithTop.coe_le_coe.mp a.2)
    simp only [Innovations.integrand,ite_eq_left hr,stopField,ite_eq_right hn,mul_zero,zero_mul,act_zero]
  exact ae_of_all _ fun ω => by simp only [Innovations.integrand,ite_eq_right hr]

theorem Law.equation (u : Law W T hD g b X Z σ) (hg : Density P T g) :
    Solution R W T (domProof D hD) (capped σ g) (stopField (liftTime σ) b) Z := by
  refine ⟨u.adapted,?_,u.continuous,capped_mem σ hg,?_⟩
  · intro s h
    obtain ⟨z,hz,_⟩ := u.continuous
    exact (Lp.memLp _).ae_eq (hz s h)
  intro s t h ht
  obtain ⟨c,hc,hi⟩ := u.increment s t h ht
  refine ⟨c,?_,hi⟩
  intro i
  filter_upwards [hc i] with r hr
  exact hr.trans (u.matching s t ht i r)

theorem formula_of_terminal
    (hb : Multiplier F U b L) (hx : Measurable[F 0] (X 0))
    (hsupp : ∀ᵐ ω ∂P, mask D (X 0 ω) = X 0 ω)
    (hv : PredictableField F v) (hr : represents P T X v)
    (hg : Density P T g) (hw : PredictableField F w) (heq : SourceRep P T g w)
    (hσ : IsStoppingTime F (liftTime σ)) (h : Bound T (X 0) v w σ n)
    (ht : ∀ t, t ≤ T → Terminal W hD b g X σ t) :
    ∃ Z, Law W T hD g b X Z σ := by
  obtain ⟨c,V,hc,hv',ha⟩ := Terminal.choose ht
  obtain ⟨M,hm⟩ := stopped_bound R hD hb hv hr hσ h.field
  let Z := reassemble hD g X V σ
  have hz (s) (hs : s ≤ T) : Measurable[F s] (Z s) :=
    reassemble_meas hD hx hw heq hσ hs (hv' s hs).right
  refine ⟨Z,?_,hz,?_,fun t hp ht => reassemble_agrees hp (ha t ht),?_⟩
  · filter_upwards [noise_zero (hc _ bot_le) (hv' _ bot_le)] with ω hh
    simp only [Z,reassemble,initTerm,drift_eq,Ioc_self,setIntegral_empty,hh,add_zero,
      op,heat,dite_eq_right (lt_irrefl _),ContinuousLinearMap.id_apply]
  · exact ((init_cont (T:=T) hD hσ hx hsupp h.start).add
      (drift_cont hD hg hw heq hσ h.forcing)).add (noise_regular hc hm hv')
  intro s t hst ht
  obtain ⟨d,hd,hi⟩ := noise_increment (hc _ ht) (hc _ (hst.trans ht)) hst
    (hv' _ ht) (hv' _ (hst.trans ht))
  refine ⟨d,hd,hi.closed.ito ?_
    (hi.mem.coeFn_toLp.trans (reassemble_increment hD hst ht hg X V σ).symm)⟩
  have ht' := hz t ht
  have hs' : Measurable[F t] (Z s) := (hz s (hst.trans ht)).mono (F.mono hst) le_rfl
  have hd' := drift_meas hD (hw.stopField hσ) (heq.stopped σ) hst ht
  letI : MeasurableSpace Ω := F t
  exact (ht'.sub ((op hD s t).continuous.measurable.comp hs')).sub hd'


end AnyRank.Caps.Channel
#print axioms AnyRank.Caps.Channel.Law.equation
#print axioms AnyRank.Caps.Channel.formula_of_terminal
