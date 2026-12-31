import L13Local

/- Gaussian order with the actual delayed averages of the prescribed
   coefficient. The only approximation limits below identify observations
   or fields of a single domain after smoothing and localization. -/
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


open OrderChain.Innovations (Layer InitialSource scheme level identifies)

abbrev Family (W : WhiteNoise P F) (T : ℝ≥0) (k : ℕ) (hd : KernelDom K) (b : ScalarField Ω) :=
  ℕ → Layer (frame k) W T hd b

def limits (T t : ℝ≥0) (D : Set ℝ) (μ : Start Ω) (R : Source Ω)
    (b u : ScalarField Ω) (X : Family W T k hd b') : Prop :=
  ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ y, ‖f y‖ ≤ M) → MemLp f 2 volume →
    TendstoInMeasure P (fun n ω => pairing f ((X n).field t ω) + atTime D μ R t f ω)
      atTop (state (sequence W T k) D K μ R b 0 u f t)

def stages (hb' : Multiplier F D' b' L') (ht : t ≤ T) (X : Family W T k hd b') :
    Levels W k hd (scheme P t hb') :=
  fun n => level hb' ((X n).eqn.shorter ht)

lemma stage_order (hb' : Multiplier F D' b' L') (ht : t ≤ T)
    {X : Family W T k hd b'} {Y : Family W T k hd' b'}
    (ha : ∀ n, InitialSource (X n) (Y n)) :
    InputOrder (scheme P t hb') (stages hb' ht X) (stages hb' ht Y) := by
  refine ⟨fun n => (ha n).starts,?_⟩
  intro n
  filter_upwards [(ha n).sources] with ω hw
  exact ae_mono (Measure.restrict_mono_set _
    (Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr ht))) hw

theorem tests (dx : Diagonal hd) (dy : Diagonal hd') (ho : Spatial.domination K K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : Projected W T D A μ R b U) (hu' : Projected W T D' A' μ' R' b' U')
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hv' : Group16Stop.Mild P F T D' A' μ' R' 0 v' (Group16Stop.white W A' T b' v'))
    (ht : t ≤ T) (hbatch : Data P t μ μ' R R')
    (hl : ∀ k, ∃ (X : Family W T k hd b') (Y : Family W T k hd' b'),
      limits T t D μ R b (U k) X ∧ limits T t D' μ' R' b' (U' k) Y ∧
      ∀ n, InitialSource (X n) (Y n))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hp : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂P, 0 ≤ state (WalshLine.integral W T) D K μ R b 0 v f t ω ∧
      state (WalshLine.integral W T) D K μ R b 0 v f t ω ≤
        state (WalshLine.integral W T) D' K' μ' R' b' 0 v' f t ω := by
  refine gaussian_tests dx dy ho hD hD' hsub hb hb' hsame hu hu' hv hv' ht hbatch ?_ hf hm hp
  intro k
  obtain ⟨X,Y,hx,hy,ha⟩ := hl k
  exact ⟨scheme P t hb',stages hb' ht X,stages hb' ht Y,hx,hy,stage_order hb' ht ha⟩

theorem fields (dx : Diagonal hd) (dy : Diagonal hd') (ho : Spatial.domination K K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : Projected W T D A μ R b U) (hu' : Projected W T D' A' μ' R' b' U')
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hv' : Group16Stop.Mild P F T D' A' μ' R' 0 v' (Group16Stop.white W A' T b' v'))
    (hl : ∀ k, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ∃ (X : Family W T k hd b') (Y : Family W T k hd' b'),
        identifies X (onD D (U k)) r.toNNReal ∧ identifies Y (onD D' (U' k)) r.toNNReal ∧
        ∀ n, InitialSource (X n) (Y n)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D v) ω p ∧ slice (onD D v) ω p ≤ slice (onD D' v') ω p := by
  refine gaussian_fields dx dy ho hD hD' hsub hb hb' hsame hu hu' hv hv' ?_
  intro k
  filter_upwards [hl k,ae_restrict_mem measurableSet_Ioc] with r hr ht
  obtain ⟨X,Y,hx,hy,ha⟩ := hr
  have hle : r.toNNReal ≤ T := (Real.toNNReal_mono ht.2).trans Real.toNNReal_coe.le
  exact ⟨scheme P r.toNNReal hb',stages hb' hle X,stages hb' hle Y,hx,hy,stage_order hb' hle ha⟩

end OrderChain.Observations
#check OrderChain.Observations.tests
#check OrderChain.Observations.fields
#print axioms OrderChain.Observations.tests
#print axioms OrderChain.Observations.fields
