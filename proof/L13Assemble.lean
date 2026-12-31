import L13Reassemble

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


/-- The terminal stochastic convolution for one fixed domain. Only the
    actual stopped integrand is evaluated, with no assumption about
    increments, continuity, or an auxiliary truncated mild solution. -/
def Terminal (W : Driver P F R) (hD : ValidDomain D) (b : ScalarField Ω)
    (g : Ω → ℝ → H) (X : ℝ≥0 → Ω → H) (σ : Ω → ℝ≥0) (t : ℝ≥0) : Prop :=
  ∃ (d : Fin R.width → Time P) (y : Ω → H),
    RepresentsInput (R:=R) hD (stopField (liftTime σ) b) X 0 t d ∧
    Ito R W 0 t d y ∧ (∀ᵐ ω ∂P, t ≤ σ ω → y ω = residual hD g X t ω)

lemma Terminal.choose (h : ∀ t, t ≤ T → Terminal W hD b g X σ t) :
    ∃ (d : ℝ≥0 → Fin R.width → Time P) (Y : ℝ≥0 → Ω → H),
      (∀ t, t ≤ T → RepresentsInput (R:=R) hD (stopField (liftTime σ) b) X 0 t (d t)) ∧
      (∀ t, t ≤ T → Ito R W 0 t (d t) (Y t)) ∧
      (∀ t, t ≤ T → ∀ᵐ ω ∂P, t ≤ σ ω → Y t ω = residual hD g X t ω) := by
  have hh (t : ℝ≥0) : ∃ (d : Fin R.width → Time P) (Y : Ω → H),
      (t ≤ T → RepresentsInput (R:=R) hD (stopField (liftTime σ) b) X 0 t d) ∧
      (t ≤ T → Ito R W 0 t d Y) ∧
      (t ≤ T → ∀ᵐ ω ∂P, t ≤ σ ω → Y ω = residual hD g X t ω) := by
    by_cases ht : t ≤ T
    · obtain ⟨d,Y,h₁,h₂,h₃⟩ := h t ht
      exact ⟨d,Y,fun _ => h₁,fun _ => h₂,fun _ => h₃⟩
    exact ⟨0,0,fun h => (ht h).elim,fun h => (ht h).elim,fun h => (ht h).elim⟩
  choose d Y hc hy ha using hh
  exact ⟨d,Y,hc,hy,ha⟩

theorem formula_of_terminal
    (hb : Multiplier F U b L) (hx : Measurable[F 0] (X 0))
    (hsupp : ∀ᵐ ω ∂P, mask D (X 0 ω) = X 0 ω)
    (hv : PredictableField F v) (hr : represents P T X v)
    (hg : Density P T g) (hw : PredictableField F w) (heq : SourceRep P T g w)
    (hσ : IsStoppingTime F (liftTime σ)) (h : Bound T (X 0) v w σ n)
    (ht : ∀ t, t ≤ T → Terminal (driver B hs he) hD b g X σ t) :
    ∃ Z, Formula B hs he T hD g b X Z σ := by
  obtain ⟨c,V,hc,hv',ha⟩ := Terminal.choose ht
  obtain ⟨M,hm⟩ := stopped_bound (profile e hs he) hD hb hv hr hσ h.field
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

end AnyRank.Caps
#check AnyRank.Caps.formula_of_terminal
#print axioms AnyRank.Caps.formula_of_terminal
