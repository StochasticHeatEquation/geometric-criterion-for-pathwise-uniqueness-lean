import L13Localization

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


/-- A solution with a single sequence of localizers per deterministic
    terminal parameter. Its zero-extended initial profile is supported in D.
    There are no hypotheses on random starts at other times or on
    mean-square continuity of the solution. -/
structure Mild (B : Brownian P F β) (hs : Smooth e) (he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C)
    (T : ℝ≥0) (hD : ValidDomain D) (g : Ω → ℝ → H) (b : ScalarField Ω)
    (X : ℝ≥0 → Ω → H) (v : ScalarField Ω) : Prop where
  initial : Measurable[F 0] (X 0)
  supported : ∀ᵐ ω ∂P, mask D (X 0 ω) = X 0 ω
  field : Group16Stop.FieldL2 P F T v
  density : Density P T g
  stateRep : represents P T X v
  stochastic : ∀ t, t ≤ T → LocalIto (driver B hs he) hD b g X t

def HasVersion (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (g : Ω → ℝ → H) :=
  ∃ w : ScalarField Ω, Group16Stop.FieldL2 P F T w ∧ SourceRep P T g w

theorem Mild.formula (u : Mild B hs he T hD g b X v)
    (hb : Multiplier F U b L) (hw : PredictableField F w) (heq : SourceRep P T g w)
    (hl : GraphLocal (driver B hs he)) (hc : GraphCut (driver B hs he))
    (hσ : IsStoppingTime F (liftTime σ)) (h : Bound T (X 0) v w σ n) :
    ∃ Z, Formula B hs he T hD g b X Z σ := by
  obtain ⟨M,hm⟩ := stopped_bound (profile e hs he) hD hb u.field.pred u.stateRep hσ h.field
  exact formula_of_terminal hb u.initial u.supported u.field.pred u.stateRep u.density hw heq hσ h
    (fun t ht => (u.stochastic t ht).terminal hl hc hσ ht hm)

theorem Mild.localInput (u : Mild B hs he T hD g b X v)
    (hb : Multiplier F U b L) (hg : HasVersion P F T g)
    (hl : GraphLocal (driver B hs he)) (hc : GraphCut (driver B hs he)) :
    ∃ w, LocalInput B hs he T hD g b X v w := by
  obtain ⟨w,hw,heq⟩ := hg
  exact ⟨w,u.initial,u.field,hw,u.density,u.stateRep,heq,
    fun _ _ hσ h => u.formula hb hw.pred heq hl hc hσ h⟩

theorem arbitrary_on_stop
    (hb : Multiplier F U b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : LocalInput B hs he T hD g b X v w) (z : LocalInput B hs he T hE k b Y v' w')
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r)
    (ht : t ≤ T) (n : ℕ) (hσ : IsStoppingTime F (liftTime σ))
    (h₁ : Bound T (X 0) v w σ n) (h₂ : Bound T (Y 0) v' w' σ n) :
    ∀ᵐ ω ∂P, t ≤ σ ω → 0 ≤ X t ω ∧ X t ω ≤ Y t ω := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with heq | hp
  · subst t
    exact hstart.mono fun _ h _ => h
  obtain ⟨Z₁,hZ₁⟩ := u.localFormula n σ hσ h₁
  obtain ⟨Z₂,hZ₂⟩ := z.localFormula n σ hσ h₂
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

theorem arbitrary_at_time
    (hb : Multiplier F U b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : LocalInput B hs he T hD g b X v w) (z : LocalInput B hs he T hE k b Y v' w')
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
  have h (n) := arbitrary_on_stop hb hsub u z hstart hsource ht n (hσ n)
    (bound n fun ω => min_le_left ..) (bound n fun ω => min_le_right ..)
  filter_upwards [ae_all_iff.mpr h,cover (X 0) u.field u.forcing,cover (Y 0) z.field z.forcing]
    with ω hw hx hy
  obtain ⟨n,h₁,h₂⟩ := (hx.and hy).exists
  exact hw n (le_min (ht.trans h₁.ge) (ht.trans h₂.ge))

theorem arbitrary_space_time
    (hb : Multiplier F U b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : LocalInput B hs he T hD g b X v w) (z : LocalInput B hs he T hE k b Y v' w')
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice v ω p ∧ slice v ω p ≤ slice v' ω p := by
  apply OrderChain.Observations.exchange u.field.pred z.field.pred
  filter_upwards [u.stateRep,z.stateRep,ae_restrict_mem measurableSet_Ioc] with r hr hu ht
  have hle : r.toNNReal ≤ T := (Real.toNNReal_mono ht.2).trans Real.toNNReal_coe.le
  filter_upwards [hr,hu,arbitrary_at_time hb hsub u z hstart hsource hle] with ω ha hc hg
  filter_upwards [ha,hc,(Lp.coeFn_nonneg _).mpr hg.1,(Lp.coeFn_le _ _).mpr hg.2] with y h₁ h₂ h₃ h₄
  rw [← h₁,← h₂]
  exact ⟨h₃,h₄⟩


theorem finite_rank_order
    (hb : Multiplier F U b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : Mild B hs he T hD g b X v) (z : Mild B hs he T hE k b Y v')
    (hg : HasVersion P F T g) (hk : HasVersion P F T k)
    (hl : GraphLocal (driver B hs he)) (hc : GraphCut (driver B hs he))
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r) :
    (∀ t, t ≤ T → ∀ᵐ ω ∂P, 0 ≤ X t ω ∧ X t ω ≤ Y t ω) ∧
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice v ω p ∧ slice v ω p ≤ slice v' ω p) := by
  obtain ⟨_,hu⟩ := u.localInput hb hg hl hc
  obtain ⟨_,hz⟩ := z.localInput hb hk hl hc
  exact ⟨fun t ht => arbitrary_at_time hb hsub hu hz hstart hsource ht,
    arbitrary_space_time hb hsub hu hz hstart hsource⟩

end AnyRank.Caps
#check AnyRank.Caps.Mild.formula
#check AnyRank.Caps.finite_rank_order
#print axioms AnyRank.Caps.Mild.formula
#print axioms AnyRank.Caps.finite_rank_order
