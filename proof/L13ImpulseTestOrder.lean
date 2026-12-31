import L13PulseTest
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}


variable {B : Integral P F T}

open Unified.LinearInputs16.Unique
open OrderChain.Terminal
variable {K : Rows A} {f : ℝ → ℝ} {M : ℝ} {t : ℝ≥0}
variable {D' : Set ℝ} {A' : Heat} {K' : Rows A'} {b' v' : ScalarField Ω} {L' : ℝ}
    {U' : ℕ → ScalarField Ω} {δ' : Option (ℝ × ℝ)} {hδ' : ValidDomain δ'}
    {n' : ℕ} {J : Inserts F n'}


open OrderChain.Analytic (domProof)
open OrderChain.Spread (forcing emitted early early_eval vector vector_pair vector_ae)
open OrderChain.Rank (H)
open scoped AnyRank.Stability

variable {q q' : Ω → ℝ}

theorem Family.test_order (a : Family B D A b d hδ I v U)
    (a' : Family B D' A' b' d' hδ' J v' U')
    (ha : ScalarAdapted B) (hd : KernelDom K) (hd' : KernelDom K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (ho : OrderedImpulses P T I J) (hs : SupportedAt P δ I t) (hs' : SupportedAt P δ' J t)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hp : ∀ y, 0 ≤ f y)
    (h₂ : MemLp f 2 volume) (ht : t ≤ T)
    (hord : ∀ k, ∀ᵐ ω ∂P, 0 ≤ testedPulse B K D b (U k) q hδ I k t h₂ ω ∧
      testedPulse B K D b (U k) q hδ I k t h₂ ω ≤
      testedPulse B K' D' b' (U' k) q' hδ' J k t h₂ ω) :
    ∀ᵐ ω ∂P, 0 ≤ tested B K D b v q δ I t f ω ∧
      tested B K D b v q δ I t f ω ≤ tested B K' D' b' v' q' δ' J t f ω := by
  have pair (i j : ℕ) : ∀ᵐ ω ∂P,
      layer T (base hδ I) i ω = T → layer T (base hδ' J) j ω = T →
      0 ≤ tested B K D b v q δ I t f ω ∧
        tested B K D b v q δ I t f ω ≤ tested B K' D' b' v' q' δ' J t f ω := by
    obtain ⟨k,hk,hx⟩ := a.pair_limit ha hd hD hb hf hm ht hs q h₂ i (k:=id) strictMono_id
    obtain ⟨l,hl,hy⟩ := a'.pair_limit ha hd' hD' hb' hf hm ht hs' q' h₂ j hk
    filter_upwards [hx,hy,ae_all_iff.mpr hord,batch_order ho hf hm hp ht]
      with ω h₁ h₂ ho' hread hi hj
    have hx' := (h₁ hi).comp hl.tendsto_atTop
    exact ⟨ge_of_tendsto hx' (Eventually.of_forall fun i => add_nonneg (ho' (k (l i))).1 hread.1),
      le_of_tendsto_of_tendsto hx' (h₂ hj)
        (Eventually.of_forall fun i => add_le_add (ho' (k (l i))).2 hread.2)⟩
  filter_upwards [layer_cover (base_mem hδ T I P),layer_cover (base_mem hδ' T J P),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (pair i)] with ω hl hr hh
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := hr
  exact hh i j hi hj

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Family.test_order
