import L13Finite
import L13Gaussian

/- Gaussian comparison with order inputs only on physical measures,
   source densities, starting states, and heat kernels. All approximation
   statements concern single domains. The coefficient used by both
   finite-rank equations is the same extension from the larger domain. -/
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


open OrderChain.Innovations (Level Partition Approximation Diagonal)
variable {k : ℕ} {hd : KernelDom K} {hd' : KernelDom K'}

structure Scheme (P : Measure Ω) (F : Filtration ℝ≥0 m) (t : ℝ≥0) (b : ScalarField Ω) where
  q : ℕ → Mesh P
  horizon : ∀ n, (q n).horizon.toNNReal = t
  grid : ∀ n, Partition (q n)
  step : ∀ n, Propagation.Simple F (q n)
  approx : ∀ n, Approximation (q n) b

abbrev Levels (W : WhiteNoise P F) (k : ℕ) (hd : KernelDom K) (S : Scheme P F t b') :=
  ∀ n, Level (frame k) W (S.q n) hd b'

variable {S : Scheme P F t b'}

def process (dx : Diagonal hd) (S : Scheme P F t b') (X : Levels W k hd S) (n : ℕ) :
    Evolution (frame k) W (S.q n) :=
  Innovations.run (S.grid n) (S.step n) (S.approx n) dx (X n)

lemma endpoint (dx : Diagonal hd) (S : Scheme P F t b') (X : Levels W k hd S) (n : ℕ) :
    (process dx S X n).value = (X n).field t :=
  congrArg (X n).field (S.horizon n)

structure InputOrder (S : Scheme P F t b') (X : Levels W k hd S) (Y : Levels W k hd' S) :
    Prop where
  starts : ∀ n, ∀ᵐ ω ∂P, 0 ≤ (X n).field 0 ω ∧ (X n).field 0 ω ≤ (Y n).field 0 ω
  source : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (S.q n).horizon),
    0 ≤ (X n).forcing ω r ∧ (X n).forcing ω r ≤ (Y n).forcing ω r

lemma input_order (dx : Diagonal hd) (dy : Diagonal hd') (ho : Spatial.domination K K')
    {X : Levels W k hd S} {Y : Levels W k hd' S} (h : InputOrder S X Y) (n : ℕ) :
    DataOrder (process dx S X n) (process dy S Y n) :=
  Innovations.data (S.grid n) (S.step n) (S.approx n) dx dy (X n) (Y n)
    ho (h.starts n) (h.source n)

def Reads (T t : ℝ≥0) (D : Set ℝ) (μ : Start Ω) (R : Source Ω)
    (b u : ScalarField Ω) (S : Scheme P F t b') (X : Levels W k hd S) : Prop :=
  ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ y, ‖f y‖ ≤ M) → MemLp f 2 volume →
    TendstoInMeasure P (fun n ω => pairing f ((X n).field t ω) + atTime D μ R t f ω)
      atTop (state (sequence W T k) D K μ R b 0 u f t)

def Fields (t : ℝ≥0) (D : Set ℝ) (u : ScalarField Ω) (S : Scheme P F t b')
    (X : Levels W k hd S) : Prop :=
  ∃ z : Ω → Rank.H, (∀ᵐ ω ∂P, ⇑(z ω) =ᵐ[volume] onD D u t ω) ∧
    TendstoInMeasure P (fun n => (X n).field t) atTop z

def identify (dx : Diagonal hd) {X : Levels W k hd S} (hr : Reads T t D μ R b v S X) :
    Identification W T t k D K μ R b v S.q where
  run := process dx S X
  read := by
    simp_rw [endpoint]
    exact hr

lemma field_id (dx : Diagonal hd) {X : Levels W k hd S} (hf : Fields t D v S X) :
    Represents W t k D v (process dx S X) := by
  unfold Represents
  simp_rw [endpoint]
  exact hf

theorem gaussian_tests (dx : Diagonal hd) (dy : Diagonal hd') (ho : Spatial.domination K K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : Projected W T D A μ R b U) (hu' : Projected W T D' A' μ' R' b' U')
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hv' : Group16Stop.Mild P F T D' A' μ' R' 0 v' (Group16Stop.white W A' T b' v'))
    (ht : t ≤ T) (hbatch : Data P t μ μ' R R')
    (hl : ∀ k, ∃ (S : Scheme P F t b') (X : Levels W k hd S) (Y : Levels W k hd' S),
      Reads T t D μ R b (U k) S X ∧ Reads T t D' μ' R' b' (U' k) S Y ∧ InputOrder S X Y)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hp : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂P, 0 ≤ state (WalshLine.integral W T) D K μ R b 0 v f t ω ∧
      state (WalshLine.integral W T) D K μ R b 0 v f t ω ≤
        state (WalshLine.integral W T) D' K' μ' R' b' 0 v' f t ω := by
  choose Z X Y hh using hl
  exact bounded_Borel hd hd' hD hD' hsub hb hb' hsame hu hu' hv hv' ht hbatch
    (q:=fun k => (Z k).q) (fun k => identify dx (hh k).1) (fun k => identify dy (hh k).2.1)
    (fun k => input_order dx dy ho (hh k).2.2) hf hm hp

theorem gaussian_fields (dx : Diagonal hd) (dy : Diagonal hd') (ho : Spatial.domination K K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : Projected W T D A μ R b U) (hu' : Projected W T D' A' μ' R' b' U')
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hv' : Group16Stop.Mild P F T D' A' μ' R' 0 v' (Group16Stop.white W A' T b' v'))
    (hl : ∀ k, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ∃ (S : Scheme P F r.toNNReal b') (X : Levels W k hd S) (Y : Levels W k hd' S),
        Fields r.toNNReal D (U k) S X ∧ Fields r.toNNReal D' (U' k) S Y ∧ InputOrder S X Y) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D v) ω p ∧ slice (onD D v) ω p ≤ slice (onD D' v') ω p := by
  refine space_time hD hD' hsub hb hb' hsame hu hu' hv hv' ?_
  intro k
  filter_upwards [hl k] with r hr
  obtain ⟨Z,X,Y,hx,hy,ha⟩ := hr
  exact ⟨Z.q,process dx Z X,process dy Z Y,field_id dx hx,field_id dy hy,
    input_order dx dy ho ha⟩

end OrderChain.Observations
#check OrderChain.Observations.gaussian_tests
#check OrderChain.Observations.gaussian_fields
#print axioms OrderChain.Observations.gaussian_tests
#print axioms OrderChain.Observations.gaussian_fields
