import L13Assemble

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


variable {τ : Ω → ℝ≥0}

/-- Existence of an ordinary (globally square integrable) Itô integral for a
    stopped integrand, with no statement about the solution or any event. -/
def HasIntegral (W : Driver P F R) (hD : ValidDomain D) (b : ScalarField Ω)
    (X : ℝ≥0 → Ω → H) (σ : Ω → ℝ≥0) (t : ℝ≥0) : Prop :=
  ∃ (d : Fin R.width → Time P) (y : Ω → H),
    RepresentsInput (R:=R) hD (stopField (liftTime σ) b) X 0 t d ∧ Ito R W 0 t d y

/-- The usual local graph definition, allowing the localizing times
    to depend on the deterministic terminal parameter of the convolution. -/
def LocalIto (W : Driver P F R) (hD : ValidDomain D) (b : ScalarField Ω)
    (g : Ω → ℝ → H) (X : ℝ≥0 → Ω → H) (t : ℝ≥0) : Prop :=
  ∃ ρ : ℕ → Ω → ℝ≥0, (∀ j, IsStoppingTime F (liftTime (ρ j))) ∧
    (∀ᵐ ω ∂P, ∀ᶠ j in atTop, t ≤ ρ j ω) ∧ ∀ j, Terminal W hD b g X (ρ j) t

/-- Locality of the ordinary Itô graph. No SPDE data enter this statement. -/
def GraphLocal (W : Driver P F R) : Prop :=
  ∀ {t : ℝ≥0} {c d : Fin R.width → Time P} {x y : Ω → H} {σ : Ω → ℝ≥0},
    Ito R W 0 t c x → Ito R W 0 t d y → IsStoppingTime F (liftTime σ) →
      (∀ i, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, r.toNNReal ≤ σ ω → c i r ω = d i r ω) →
        ∀ᵐ ω ∂P, t ≤ σ ω → x ω = y ω

/-- Relocalization of the ordinary Itô graph at a different square-integrable cut.
    This statement involves no mild equation or agreement of processes. -/
def GraphCut (W : Driver P F R) : Prop :=
  ∀ {D : Domain} {hD : ValidDomain D} {b : ScalarField Ω} {X : ℝ≥0 → Ω → H}
    {t T : ℝ≥0} {σ : Ω → ℝ≥0} {M : ℝ × Ω → ℝ} {ρ : ℕ → Ω → ℝ≥0},
      t ≤ T → IsStoppingTime F (liftTime σ) →
      EnergyBound P R hD T (stopField (liftTime σ) b) X M →
      (∀ j, IsStoppingTime F (liftTime (ρ j))) → (∀ᵐ ω ∂P, ∀ᶠ j in atTop, t ≤ ρ j ω) →
      (∀ j, HasIntegral W hD b X (ρ j) t) → HasIntegral W hD b X σ t

lemma stopped_inputs_eq {c d : Fin R.width → Time P}
    (hc : RepresentsInput (R:=R) hD (stopField (liftTime σ) b) X 0 t c)
    (hd : RepresentsInput (R:=R) hD (stopField (liftTime τ) b) X 0 t d)
    (i : Fin R.width) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, r.toNNReal ≤ min (σ ω) (τ ω) → c i r ω = d i r ω := by
  filter_upwards [hc i,hd i] with r h h'
  filter_upwards [h,h'] with ω h₁ h₂ hω
  have ha := (le_min_iff.mp hω).1
  have hb := (le_min_iff.mp hω).2
  simp only [h₁,h₂,Innovations.integrand,stopField,liftTime,WithTop.coe_le_coe,ha,hb]

lemma min_stop (hs : IsStoppingTime F (liftTime σ)) (ht : IsStoppingTime F (liftTime τ)) :
    IsStoppingTime F (liftTime (fun ω => min (σ ω) (τ ω))) := by
  have he : liftTime (fun ω => min (σ ω) (τ ω)) =
      (fun ω => min (liftTime σ ω) (liftTime τ ω)) := by
    funext ω
    simp [liftTime,WithTop.coe_min]
  rw [he]
  exact hs.min ht

theorem LocalIto.relocalize (h : LocalIto W hD b g X t)
    (hlocal : GraphLocal W) (hσ : IsStoppingTime F (liftTime σ))
    (hi : HasIntegral W hD b X σ t) : Terminal W hD b g X σ t := by
  obtain ⟨ρ,hρ,hcover,hu⟩ := h
  obtain ⟨c,x,hc,hx⟩ := hi
  refine ⟨c,x,hc,hx,?_⟩
  have he (j) : ∀ᵐ ω ∂P, t ≤ σ ω → t ≤ ρ j ω → x ω = residual hD g X t ω := by
    obtain ⟨d,y,hd,hy,ha⟩ := hu j
    have hh := hlocal hx hy (min_stop hσ (hρ j)) (stopped_inputs_eq hc hd)
    filter_upwards [ha,hh] with ω hₐ hₑ h₁ h₂
    exact (hₑ (le_min h₁ h₂)).trans (hₐ h₂)
  filter_upwards [ae_all_iff.mpr he,hcover] with ω hw hh hσ'
  obtain ⟨j,hj⟩ := hh.exists
  exact hw j hσ' hj

theorem LocalIto.terminal (h : LocalIto W hD b g X t)
    (hlocal : GraphLocal W) (hcut : GraphCut W)
    (hσ : IsStoppingTime F (liftTime σ)) (ht : t ≤ T)
    {M : ℝ × Ω → ℝ} (hm : EnergyBound P R hD T (stopField (liftTime σ) b) X M) :
    Terminal W hD b g X σ t := by
  apply h.relocalize hlocal hσ
  obtain ⟨ρ,hρ,hcover,hu⟩ := h
  refine hcut ht hσ hm hρ hcover ?_
  intro j
  obtain ⟨d,y,hd,hy,_⟩ := hu j
  exact ⟨d,y,hd,hy⟩

end AnyRank.Caps
#check AnyRank.Caps.LocalIto.terminal
#print axioms AnyRank.Caps.LocalIto.terminal
