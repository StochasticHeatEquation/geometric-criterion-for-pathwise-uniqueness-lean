import L13Batch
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

def pulse_reading (hδ : ValidDomain δ) (I : Inserts F n) (ω : Ω)
    (k : ℕ) (t : ℝ≥0) (hf : MemLp f 2 volume) :=
  ⟪hf.toLp _, Spatial.source (domProof δ hδ) 0 t (forcing hδ I ω k)⟫

lemma pulse_reading_eq (hδ : ValidDomain δ) (I : Inserts F n) (ω : Ω)
    (k : ℕ) (t : ℝ≥0) (hf : MemLp f 2 volume) :
    pulse_reading hδ I ω k t hf + batch I ω t f = Spread.read δ I ω k t f := by
  unfold pulse_reading batch Spread.read
  rw [Spread.duhamel,inner_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : I.time i ω < (t:Impulse.Time)
  · have h' : I.time i ω < ((t:ℝ).toNNReal : Impulse.Time) := by rwa [Real.toNNReal_coe]
    have hp := sub_pos.mpr (Impulse.lag_pos h')
    rw [ite_eq_left h,ite_eq_right h.ne,add_zero,emitted,ite_eq_left h,real_inner_smul_right,
      vector_pair hδ _ hp,Spread.trial_eq hδ _ _ _ _ hf]
    unfold Spread.obs
    rw [← Spread.exchange hδ hp (I.mass i ω) hf]
    congr 1
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [hy]
  simp only [ite_eq_right h,emitted,smul_zero,inner_zero_right,zero_add]

theorem pulse_pair_exact (hδ : ValidDomain δ) (I : Inserts F n) (ω : Ω) (t : ℝ≥0)
    (hf : MemLp f 2 volume) (hsupp : ∀ i, I.time i ω = (t:Impulse.Time) →
      ∀ᵐ y ∂(I.mass i ω).toMeasure, y ∈ spatialDomain δ) :
    ∀ᶠ k in atTop, pulse_reading hδ I ω k t hf + batch I ω t f = echo δ I ω t f := by
  simp_rw [pulse_reading_eq]
  exact Spread.end_read hδ I ω t hf hsupp

def tested (B : Integral P F T) (K : Rows A) (D : Set ℝ)
    (b v : ScalarField Ω) (q : Ω → ℝ) (δ : Option (ℝ × ℝ)) (I : Inserts F n)
    (t : ℝ≥0) (f : ℝ → ℝ) (ω : Ω) :=
  q ω + echo δ I ω t f + B.scalar (testField D K f t b v) t ω

def testedPulse (B : Integral P F T) (K : Rows A) (D : Set ℝ)
    (b v : ScalarField Ω) (q : Ω → ℝ) (hδ : ValidDomain δ) (I : Inserts F n)
    (k : ℕ) (t : ℝ≥0) (hf : MemLp f 2 volume) (ω : Ω) :=
  q ω + pulse_reading hδ I ω k t hf + B.scalar (testField D K f t b v) t ω

def SupportedAt (P : Measure Ω) (δ : Option (ℝ × ℝ)) (I : Inserts F n) (t : ℝ≥0) :=
  ∀ᵐ ω ∂P, ∀ i, I.time i ω = (t : Impulse.Time) →
    ∀ᵐ y ∂(I.mass i ω).toMeasure, y ∈ spatialDomain δ

theorem Family.pair_limit (a : Family B D A b d hδ I v U)
    (ha : ScalarAdapted B) (hd : KernelDom K) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (ht : t ≤ T) (hs : SupportedAt P δ I t) (q : Ω → ℝ) (h₂ : MemLp f 2 volume)
    (j : ℕ) {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, layer T (base hδ I) j ω = T →
      Tendsto (fun i => testedPulse B K D b (U (k (l i))) q hδ I (k (l i)) t h₂ ω +
        batch I ω t f) atTop (𝓝 (tested B K D b v q δ I t f ω)) := by
  obtain ⟨l,hl,hp⟩ := a.reading ha hd hD hb hf hm ht j hk
  refine ⟨l,hl,?_⟩
  filter_upwards [hp,hs] with ω hw hh he
  have hm' := ((hk.comp hl).tendsto_atTop).eventually (pulse_pair_exact hδ I ω t h₂ hh)
  refine ((hw he).const_add (q ω + echo δ I ω t f)).congr' ?_
  filter_upwards [hm'] with i hi
  dsimp only [testedPulse,Function.comp_apply] at *
  rw [← hi]
  ring

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Family.pair_limit
