import L13Observe

/- Conditional Gaussian comparison for the ACTUAL white integral.
   The hypotheses are local, single-domain approximation statements,
   and order of deterministic steps, starts and sources. In particular,
   there is no hypothesis of order for the projected stochastic fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Observations
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16 Unified.LinearInputs16.Unique
open OrderChain.Smooth (Frame frame strong)
open OrderChain.Discrete (Evolution Mesh DataOrder pairing)
open OrderChain.SpatialInput (sequence sequence_spec)
set_option maxHeartbeats 950000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b b' : ScalarField Ω}
    {D D' : Set ℝ} {μ μ' : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ} {M L L' : ℝ}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {A A' : Heat} {K : Rows A} {K' : Rows A'}
    {U U' : ℕ → ScalarField Ω}

def Projected (W : WhiteNoise P F) (T : ℝ≥0) (D : Set ℝ) (A : Heat)
    (μ : Start Ω) (R : Source Ω) (b : ScalarField Ω) (U : ℕ → ScalarField Ω) :=
  ∀ k, Group16Stop.Mild P F T D A μ R 0 (U k)
    ((sequence W T k).vector (drive A T b (U k)) T)

theorem bounded_Borel (hd : KernelDom K) (hd' : KernelDom K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : Projected W T D A μ R b U) (hu' : Projected W T D' A' μ' R' b' U')
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hv' : Group16Stop.Mild P F T D' A' μ' R' 0 v' (Group16Stop.white W A' T b' v'))
    (ht : t ≤ T) (hbatch : Data P t μ μ' R R')
    {q : ℕ → ℕ → Mesh P}
    (left : ∀ k, Identification W T t k D K μ R b (U k) (q k))
    (right : ∀ k, Identification W T t k D' K' μ' R' b' (U' k) (q k))
    (ordered : ∀ k n, DataOrder ((left k).run n) ((right k).run n))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hp : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂P, 0 ≤ state (WalshLine.integral W T) D K μ R b 0 v f t ω ∧
      state (WalshLine.integral W T) D K μ R b 0 v f t ω ≤
        state (WalshLine.integral W T) D' K' μ' R' b' 0 v' f t ω := by
  refine Borel.bounded_tests (WalshLine.integral W T) (WalshLine.spec W T).adapt hd hd'
    hD hD' hb hb' hv.1 hv'.1 ht ?_ hf hm hp
  intro g hg hgM hgp hg2
  refine Terminal.same_W_terminal (sequence_spec W T) strong hd hd' hD hD' hsub hb hb'
    hsame hu hu' hv hv' hg hgM hgp ht ?_
  intro k
  exact Discrete.read_limit (ordered k) hg2 hgp (batch_order hsub hbatch hg hgM hgp)
    ((left k).read _ M hg hgM hg2) ((right k).read _ M hg hgM hg2)

theorem field_slice {q : ℕ → Mesh P} {k : ℕ} {X Y : ∀ n, Evolution (frame k) W (q n)}
    (hl : Represents W t k D v X) (hr : Represents W t k D' v' Y)
    (ho : ∀ n, DataOrder (X n) (Y n)) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂volume, 0 ≤ onD D v t ω y ∧ onD D v t ω y ≤ onD D' v' t ω y := by
  obtain ⟨x,hx,h₁⟩ := hl
  obtain ⟨z,hz,h₂⟩ := hr
  filter_upwards [hx,hz,Discrete.field_limit ho h₁ h₂] with ω hl hr he
  filter_upwards [hl,hr,(Lp.coeFn_le _ _).mpr he.1,(Lp.coeFn_le _ _).mpr he.2,
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y ha hb hc hd hz
  rw [hz,Pi.zero_apply,ha] at hc
  rw [ha,hb] at hd
  exact ⟨hc,hd⟩

theorem space_time
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : Projected W T D A μ R b U) (hu' : Projected W T D' A' μ' R' b' U')
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hv' : Group16Stop.Mild P F T D' A' μ' R' 0 v' (Group16Stop.white W A' T b' v'))
    (happrox : ∀ k, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ∃ (q : ℕ → Mesh P) (X Y : ∀ n, Evolution (frame k) W (q n)),
        Represents W r.toNNReal k D (U k) X ∧ Represents W r.toNNReal k D' (U' k) Y ∧
        ∀ n, DataOrder (X n) (Y n)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D v) ω p ∧ slice (onD D v) ω p ≤ slice (onD D' v') ω p := by
  refine Projection.same_W_spacetime (sequence_spec W T) strong hD hD' hsub hb hb'
    hsame hu hu' hv hv' ?_
  intro k
  refine exchange (domain_pred hD (hu k).1.pred) (domain_pred hD' (hu' k).1.pred) ?_
  filter_upwards [happrox k] with r he
  obtain ⟨q,X,Y,hl,hr,ho⟩ := he
  exact field_slice hl hr ho

end OrderChain.Observations
#check OrderChain.Observations.bounded_Borel
#check OrderChain.Observations.space_time
#print axioms OrderChain.Observations.bounded_Borel
#print axioms OrderChain.Observations.space_time
