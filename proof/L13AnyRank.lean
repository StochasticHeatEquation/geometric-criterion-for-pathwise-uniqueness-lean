import L13Brownian
import L13GLocal

/- Original, arbitrary bounded smooth factors and the same given vector
   Brownian motion in both domains. The second assertion compares the
   scalar representatives in space-time from deterministic-time laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank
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

open scoped ContDiff in
abbrev driver (B : Brownian P F β) (hs : ∀ i, ContDiff ℝ ∞ (e i))
    (he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C) :=
  Brownian.driver (profile e hs he) (Y:=β) B

open scoped ContDiff in
abbrev Equation (B : Brownian P F β) (hs : ∀ i, ContDiff ℝ ∞ (e i))
    (he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C) (T : ℝ≥0) (hD : ValidDomain D)
    (g : Ω → ℝ → H) (b : ScalarField Ω) (X : ℝ≥0 → Ω → H) :=
  Solution (profile e hs he) (driver B hs he) T (domProof D hD) g b X

open scoped ContDiff in
abbrev Smooth (e : Fin N → ℝ → ℝ) := ∀ i, ContDiff ℝ ∞ (e i)

variable {B : Brownian P F β} {hs : Smooth e}
   {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}

theorem at_time
    (hb : Multiplier F (spatialDomain E) b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : Equation B hs he T hD g b X) (w : Equation B hs he T hE k b Y)
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r)
    (ht : t ≤ T) : ∀ᵐ ω ∂P, 0 ≤ X t ω ∧ X t ω ≤ Y t ω :=
  Innovations.at_time hb u w (diagonal D hD) (diagonal E hE) (domination hD hE hsub)
    hstart hsource ht

def represents (P : Measure Ω) (T : ℝ≥0) (X : ℝ≥0 → Ω → H) (v : ScalarField Ω) :=
  ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P, ⇑(X r.toNNReal ω) =ᵐ[volume] v r.toNNReal ω

theorem space_time
    (hb : Multiplier F (spatialDomain E) b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : Equation B hs he T hD g b X) (w : Equation B hs he T hE k b Y)
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r)
    (hv : PredictableField F v) (hv' : PredictableField F v')
    (hx : represents P T X v) (hy : represents P T Y v') :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice v ω p ∧ slice v ω p ≤ slice v' ω p := by
  apply OrderChain.Observations.exchange hv hv'
  filter_upwards [hx,hy,ae_restrict_mem measurableSet_Ioc] with r hr hu ht
  have hle : r.toNNReal ≤ T := (Real.toNNReal_mono ht.2).trans Real.toNNReal_coe.le
  filter_upwards [hr,hu,at_time hb hsub u w hstart hsource hle] with ω ha hc hg
  filter_upwards [ha,hc,(Lp.coeFn_nonneg _).mpr hg.1,(Lp.coeFn_le _ _).mpr hg.2] with y h₁ h₂ h₃ h₄
  rw [← h₁,← h₂]
  exact ⟨h₃,h₄⟩

end AnyRank
#check AnyRank.at_time
#check AnyRank.space_time
#print axioms AnyRank.at_time
#print axioms AnyRank.space_time
