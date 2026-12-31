import L13Channel
import L13BorelPhysical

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



open OrderChain.Smooth (Frame)

def spatialProfile (A : Frame) : Profile where
  width := A.width
  e := A.e
  meas := A.meas
  uniform := A.uniform

def onWhite (A : Frame) (N : WhiteNoise P F) : Driver P F (spatialProfile A) where
  path := OrderChain.Coordinate.beta A N
  continuous := ae_of_all _ fun ω i => OrderChain.Coordinate.continuous A N i ω
  adapted := OrderChain.Coordinate.adapted A N
  mem i _ _ h := OrderChain.Coordinate.inc_mem A N i h
  centered i _ _ _ h ha := OrderChain.Coordinate.centered A N i h ha
  cov i j _ _ _ h ha := OrderChain.Coordinate.conditional_covariance A N i j h ha

structure Direct (W : Driver P F R) (T : ℝ≥0) (hD : ValidDomain D) (g : Ω → ℝ → H)
    (b : ScalarField Ω) (X : ℝ≥0 → Ω → H) (v w : ScalarField Ω) : Prop where
  initial : Measurable[F 0] (X 0)
  supported : ∀ᵐ ω ∂P, mask D (X 0 ω) = X 0 ω
  field : Group16Stop.FieldL2 P F T v
  forcing : Group16Stop.FieldL2 P F T w
  density : Density P T g
  stateRep : represents P T X v
  version : SourceRep P T g w
  terminal : ∀ n σ, IsStoppingTime F (liftTime σ) → Bound T (X 0) v w σ n →
    ∀ t, t ≤ T → Terminal W hD b g X σ t

theorem Direct.law (u : Direct W T hD g b X v w) (hb : Multiplier F U b L)
    (hσ : IsStoppingTime F (liftTime σ)) (h : Bound T (X 0) v w σ n) :
    ∃ Z, Law W T hD g b X Z σ :=
  formula_of_terminal hb u.initial u.supported u.field.pred u.stateRep u.density
    u.forcing.pred u.version hσ h (u.terminal n σ hσ h)

theorem direct_on_stop
    (hb : Multiplier F U b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : Direct W T hD g b X v w) (z : Direct W T hE k b Y v' w')
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r)
    (ht : t ≤ T) (n : ℕ) (hσ : IsStoppingTime F (liftTime σ))
    (h₁ : Bound T (X 0) v w σ n) (h₂ : Bound T (Y 0) v' w' σ n) :
    ∀ᵐ ω ∂P, t ≤ σ ω → 0 ≤ X t ω ∧ X t ω ≤ Y t ω := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with heq | hp
  · subst t
    exact hstart.mono fun _ h _ => h
  obtain ⟨Z₁,hZ₁⟩ := u.law hb hσ h₁
  obtain ⟨Z₂,hZ₂⟩ := z.law hb hσ h₂
  have hf : ∀ᵐ ω ∂P, 0 ≤ Z₁ 0 ω ∧ Z₁ 0 ω ≤ Z₂ 0 ω := by
    filter_upwards [hstart,hZ₁.start,hZ₂.start] with ω hh hx hy
    rw [hx,hy,beginAt,beginAt]
    split
    · exact hh
    exact ⟨le_rfl,le_rfl⟩
  have hcmp := Innovations.at_time (multiplier hb hσ)
    (hZ₁.equation u.density) (hZ₂.equation z.density) (diagonal D hD) (diagonal E hE)
    (domination hD hE hsub) hf (capped_order σ hsource) ht
  filter_upwards [hcmp,hZ₁.agrees _ hp ht,hZ₂.agrees _ hp ht] with ω hw hx hy h
  rwa [← hx h,← hy h]

theorem direct_at_time
    (hb : Multiplier F U b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : Direct W T hD g b X v w) (z : Direct W T hE k b Y v' w')
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r)
    (ht : t ≤ T) : ∀ᵐ ω ∂P, 0 ≤ X t ω ∧ X t ω ≤ Y t ω := by
  let τ := fun n ω => min (stop T (X 0) v w n ω) (stop T (Y 0) v' w' n ω)
  have hσ (n) : IsStoppingTime F (liftTime (τ n)) := by
    have hh := (stop_stop u.initial u.field.pred u.forcing.pred T n).min
      (stop_stop z.initial z.field.pred z.forcing.pred T n)
    have hEq : liftTime (τ n) = (fun ω =>
        min (liftTime (stop T (X 0) v w n) ω) (liftTime (stop T (Y 0) v' w' n) ω)) := by
      funext ω
      simp [liftTime,τ,WithTop.coe_min]
    exact hEq.symm ▸ hh
  have h (n) := direct_on_stop hb hsub u z hstart hsource ht n (hσ n)
    (bound n fun ω => min_le_left ..) (bound n fun ω => min_le_right ..)
  filter_upwards [ae_all_iff.mpr h,cover (X 0) u.field u.forcing,cover (Y 0) z.field z.forcing]
    with ω hw hx hy
  obtain ⟨n,h₁,h₂⟩ := (hx.and hy).exists
  exact hw n (le_min (ht.trans h₁.ge) (ht.trans h₂.ge))

theorem direct_space_time
    (hb : Multiplier F U b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : Direct W T hD g b X v w) (z : Direct W T hE k b Y v' w')
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice v ω p ∧ slice v ω p ≤ slice v' ω p := by
  apply OrderChain.Observations.exchange u.field.pred z.field.pred
  filter_upwards [u.stateRep,z.stateRep,ae_restrict_mem measurableSet_Ioc] with r hr hu ht
  have hle : r.toNNReal ≤ T := (Real.toNNReal_mono ht.2).trans Real.toNNReal_coe.le
  filter_upwards [hr,hu,direct_at_time hb hsub u z hstart hsource hle] with ω ha hc hg
  filter_upwards [ha,hc,(Lp.coeFn_nonneg _).mpr hg.1,(Lp.coeFn_le _ _).mpr hg.2] with y h₁ h₂ h₃ h₄
  rw [← h₁,← h₂]
  exact ⟨h₃,h₄⟩



end AnyRank.Caps.Channel
#print axioms AnyRank.Caps.Channel.onWhite
#print axioms AnyRank.Caps.Channel.direct_at_time
#print axioms AnyRank.Caps.Channel.direct_space_time
