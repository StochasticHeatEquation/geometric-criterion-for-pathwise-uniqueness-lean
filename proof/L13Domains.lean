import L13Diagonal

/- Specify the canonical free or analytic Dirichlet heat kernel on each
   domain. No kernel domination, continuity, mesh, stochastic comparison
   or convergence of the discretization is assumed by these entry points. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Analytic
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
set_option maxHeartbeats 750000

open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Innovations (Solution Layer InitialSource identifies)
open OrderChain.Observations (Projected Data Family atTime)
open OrderChain.Smooth (Frame frame)
open OrderChain.SpatialInput (sequence)
open OrderChain.Rank (H)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b b' : ScalarField Ω} {D E : Domain}
  {μ μ' : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ} {M L L' : ℝ}
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
  {U U' : ℕ → ScalarField Ω} {hD : ValidDomain D} {hE : ValidDomain E}

abbrev domProof (D : Domain) (hD : ValidDomain D) := analyticRows_dom D hD

theorem finite_rank {A : Frame} {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}
    (hb : Multiplier F (spatialDomain E) b L) (hsub : spatialDomain D ⊆ spatialDomain E)
    (u : Solution A W T (domProof D hD) g b X) (w : Solution A W T (domProof E hE) k b Y)
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ k ω r)
    (ht : t ≤ T) : ∀ᵐ ω ∂P, 0 ≤ X t ω ∧ X t ω ≤ Y t ω :=
  Innovations.at_time hb u w (diagonal D hD) (diagonal E hE) (domination hD hE hsub)
    hstart hsource ht

lemma exact_state (hD : ValidDomain D) (B : Integral P F T)
    (hb : Multiplier F (spatialDomain D) b L) (f : ℝ → ℝ) :
    state B (spatialDomain D) (analyticRows D hD) μ R b 0 v f t =
      AnalyticState D B μ R b 0 v f t := by
  have hc : Multiplier F (spatialDomain D) 0 0 :=
    ⟨(Projection.zero_field P F T).pred,le_rfl,fun _ _ _ => by simp,fun _ _ _ _ => rfl⟩
  exact funext (analytic_state_eq D hD B hb hc f t)

def reads (T t : ℝ≥0) (D : Domain) (hD : ValidDomain D) (μ : Start Ω) (R : Source Ω)
    (b v : ScalarField Ω) {k : ℕ} (X : Family W T k (domProof D hD) b') :=
  ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ y, ‖f y‖ ≤ M) → MemLp f 2 volume →
    TendstoInMeasure P (fun n ω => Discrete.pairing f ((X n).field t ω) +
      atTime (spatialDomain D) μ R t f ω) atTop
      (AnalyticState D (sequence W T k) μ R b 0 v f t)

theorem tests (hD : ValidDomain D) (hE : ValidDomain E)
    (hsub : spatialDomain D ⊆ spatialDomain E)
    (hb : Multiplier F (spatialDomain D) b L) (hb' : Multiplier F (spatialDomain E) b' L')
    (hsame : ∀ s ω y, y ∈ spatialDomain D → b s ω y = b' s ω y)
    (hu : Projected W T (spatialDomain D) (stableHeat D) μ R b U)
    (hu' : Projected W T (spatialDomain E) (stableHeat E) μ' R' b' U')
    (hv : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R 0 v
      (Group16Stop.white W (stableHeat D) T b v))
    (hv' : Group16Stop.Mild P F T (spatialDomain E) (stableHeat E) μ' R' 0 v'
      (Group16Stop.white W (stableHeat E) T b' v'))
    (ht : t ≤ T) (hbatch : Data P t μ μ' R R')
    (hl : ∀ k, ∃ (X : Family W T k (domProof D hD) b') (Y : Family W T k (domProof E hE) b'),
      reads T t D hD μ R b (U k) X ∧ reads T t E hE μ' R' b' (U' k) Y ∧
      ∀ n, InitialSource (X n) (Y n))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hp : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂P, 0 ≤ AnalyticState D (WalshLine.integral W T) μ R b 0 v f t ω ∧
      AnalyticState D (WalshLine.integral W T) μ R b 0 v f t ω ≤
        AnalyticState E (WalshLine.integral W T) μ' R' b' 0 v' f t ω := by
  rw [← exact_state hD _ hb f,← exact_state hE _ hb' f]
  refine Observations.tests (diagonal D hD) (diagonal E hE) (domination hD hE hsub)
    (spatialDomain_meas _) (spatialDomain_meas _) hsub hb hb' hsame hu hu' hv hv' ht hbatch
    ?_ hf hm hp
  intro k
  obtain ⟨X,Y,hx,hy,hz⟩ := hl k
  refine ⟨X,Y,?_,?_,hz⟩
  · intro g N hg hN h2
    rw [exact_state hD _ hb g]
    exact hx g N hg hN h2
  intro g N hg hN h2
  rw [exact_state hE _ hb' g]
  exact hy g N hg hN h2

theorem fields (hD : ValidDomain D) (hE : ValidDomain E)
    (hsub : spatialDomain D ⊆ spatialDomain E)
    (hb : Multiplier F (spatialDomain D) b L) (hb' : Multiplier F (spatialDomain E) b' L')
    (hsame : ∀ s ω y, y ∈ spatialDomain D → b s ω y = b' s ω y)
    (hu : Projected W T (spatialDomain D) (stableHeat D) μ R b U)
    (hu' : Projected W T (spatialDomain E) (stableHeat E) μ' R' b' U')
    (hv : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R 0 v
      (Group16Stop.white W (stableHeat D) T b v))
    (hv' : Group16Stop.Mild P F T (spatialDomain E) (stableHeat E) μ' R' 0 v'
      (Group16Stop.white W (stableHeat E) T b' v'))
    (hl : ∀ k, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ∃ (X : Family W T k (domProof D hD) b') (Y : Family W T k (domProof E hE) b'),
        identifies X (onD (spatialDomain D) (U k)) r.toNNReal ∧
        identifies Y (onD (spatialDomain E) (U' k)) r.toNNReal ∧
        ∀ n, InitialSource (X n) (Y n)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD (spatialDomain D) v) ω p ∧
        slice (onD (spatialDomain D) v) ω p ≤ slice (onD (spatialDomain E) v') ω p :=
  Observations.fields (diagonal D hD) (diagonal E hE) (domination hD hE hsub)
    (spatialDomain_meas _) (spatialDomain_meas _) hsub hb hb' hsame hu hu' hv hv' hl

end OrderChain.Analytic
#check OrderChain.Analytic.finite_rank
#check OrderChain.Analytic.tests
#check OrderChain.Analytic.fields
#print axioms OrderChain.Analytic.finite_rank
#print axioms OrderChain.Analytic.tests
#print axioms OrderChain.Analytic.fields
