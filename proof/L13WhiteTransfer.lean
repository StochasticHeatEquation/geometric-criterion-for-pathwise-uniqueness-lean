import L13WhiteLimit
import OrderBorel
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


variable {B : Integral P F T}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}

open Unified.Physical27
open OrderChain.Analytic (domProof op)
open Unified.LinearInputs16.Unique
open OrderChain.Terminal
open OrderChain.Rank (H)
open OrderChain.Spread (forcing forcing_mem forcing_meas forcing_order)
open scoped AnyRank.Stability
variable {δ' : Option (ℝ × ℝ)} {hδ' : ValidDomain δ'}
   {n' : ℕ} {J : Inserts F n'} {b' v' : ScalarField Ω} {L' : ℝ}
   {M : ℝ} {f : ℝ → ℝ} {t : ℝ≥0}

variable {x x' : Ω → H} {g g' : Ω → ℝ → H} {y y' : Ω → Plane → ℝ}

variable {W : WhiteNoise P F} {Q : Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}

open OrderChain.Analytic (mask)
open AnyRank.Caps (Density HasVersion source_version)

variable {Bₙ : ℕ → Integral P F T} {Qₙ : ℕ → Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}
    {K : Rows A}

theorem transfer_fields {D' : Set ℝ} {A' : Heat} {b' : ScalarField Ω} {L' : ℝ}
    {U' : ℕ → ScalarField Ω} {v' : ScalarField Ω}
    (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (_hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (_hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : ∀ k, Driven (Bₙ k) D A b (U k) d)
    (hu' : ∀ k, Driven (Bₙ k) D' A' b' (U' k) d')
    (hv : Driven (WalshLine.integral W T) D A b v d)
    (hv' : Driven (WalshLine.integral W T) D' A' b' v' d')
    (ho : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D (U k)) ω p ∧
      slice (onD D (U k)) ω p ≤ slice (onD D' (U' k)) ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D v) ω p ∧ slice (onD D v) ω p ≤ slice (onD D' v') ω p := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  obtain ⟨η,hη,hr⟩ := half_level 2 L
  obtain ⟨ξ,hξ,hq'⟩ := half_level 2 L'
  have H n := white_layer h hq hD hb hu hv hη hr n
  have H' n := white_layer h hq hD' hb' hu' hv' hξ hq' n
  have pair (n m : ℕ) : ∀ᵐ ω ∂P, layer T v n ω = T → layer T v' m ω = T →
      ∀ᵐ p ∂Clock.spaceTime T,
        0 ≤ slice (onD D v) ω p ∧ slice (onD D v) ω p ≤ slice (onD D' v') ω p := by
    obtain ⟨k,hk,ha⟩ := (H n).exists_seq_tendsto_ae
    obtain ⟨l,hl,hb₁⟩ := ((H' m).comp hk.tendsto_atTop).exists_seq_tendsto_ae
    have ht : ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ T := by
      rw [spaceTime_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
      exact Real.toNNReal_le_iff_le_coe.mpr hp.2
    filter_upwards [Measure.ae_ae_of_ae_prod ha, Measure.ae_ae_of_ae_prod hb₁,
      ae_all_iff.mpr ho] with ω hw₁ hw₂ hw₃ hn hm
    filter_upwards [hw₁,hw₂,ae_all_iff.mpr hw₃,ht] with p hx hy hz hp
    have hx' := (recover_limit (D:=D) (U:=U) (η:=η) (k:=k) hn hp hx).comp
      hl.tendsto_atTop
    have hy' := recover_limit (D:=D') (U:=U') (η:=ξ) (k:=k ∘ l) hm hp hy
    exact ⟨ge_of_tendsto hx' (Eventually.of_forall fun i => (hz (k (l i))).1),
      le_of_tendsto_of_tendsto hx' hy' (Eventually.of_forall fun i => (hz (k (l i))).2)⟩
  filter_upwards [layer_cover hv.1,layer_cover hv'.1,ae_all_iff.mpr
    (fun n => ae_all_iff.mpr (pair n))] with ω hl hr hh
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  exact hh n m hn hm


def reading (B : Integral P F T) (D : Set ℝ) (K : Rows A) (q : Ω → ℝ)
    (b v : ScalarField Ω) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  q ω + B.scalar (testField D K f t b v) t ω

variable {q q' : Ω → ℝ}
theorem white_subseq (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hd : KernelDom K) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hu : ∀ k, Driven (Bₙ k) D A b (U k) d)
    (hv : Driven (WalshLine.integral W T) D A b v d)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (ht : t ≤ T) (n : ℕ)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, layer T v n ω = T →
      Tendsto (fun i => reading (Bₙ (k (l i))) D K q b (U (k (l i))) f t ω)
        atTop (𝓝 (reading (WalshLine.integral W T) D K q b v f t ω)) := by
  have hlim := white_read h hq hd hD hb hu hv hf hm t n
  obtain ⟨l,hl,hp⟩ := (hlim.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  have hs := layer_stop hv.1 n
  have h₁ i := part_at (Bₙ i) hd hD hf hm hb (hu i).1 hs ht
  have h₂ := part_at (WalshLine.integral W T) hd hD hf hm hb hv.1 hs ht
  filter_upwards [hp,ae_all_iff.mpr h₁,h₂] with ω hw he he' hω
  have hw' : Tendsto
      (fun i => (Bₙ (k (l i))).scalar (testField D K f t b (U (k (l i)))) t ω)
      atTop (𝓝 ((WalshLine.integral W T).scalar (testField D K f t b v) t ω)) := by
    rw [← he' hω]
    exact hw.congr' (Eventually.of_forall fun i => he _ hω)
  unfold reading
  exact tendsto_const_nhds.add hw'

theorem transfer_read {D' : Set ℝ} {A' : Heat} {K' : Rows A'}
    {b' : ScalarField Ω} {L' : ℝ}
    {U' : ℕ → ScalarField Ω} {v' : ScalarField Ω}
    (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hd : KernelDom K) (hd' : KernelDom K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (_hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (_hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : ∀ k, Driven (Bₙ k) D A b (U k) d)
    (hu' : ∀ k, Driven (Bₙ k) D' A' b' (U' k) d')
    (hv : Driven (WalshLine.integral W T) D A b v d)
    (hv' : Driven (WalshLine.integral W T) D' A' b' v' d')
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (_hpos : ∀ y, 0 ≤ f y) (ht : t ≤ T)
    (ho : ∀ k, ∀ᵐ ω ∂P, 0 ≤ reading (Bₙ k) D K q b (U k) f t ω ∧
      reading (Bₙ k) D K q b (U k) f t ω ≤ reading (Bₙ k) D' K' q' b' (U' k) f t ω) :
    ∀ᵐ ω ∂P, 0 ≤ reading (WalshLine.integral W T) D K q b v f t ω ∧
      reading (WalshLine.integral W T) D K q b v f t ω ≤
        reading (WalshLine.integral W T) D' K' q' b' v' f t ω := by
  have pair (n m : ℕ) : ∀ᵐ ω ∂P, layer T v n ω = T → layer T v' m ω = T →
      0 ≤ reading (WalshLine.integral W T) D K q b v f t ω ∧
      reading (WalshLine.integral W T) D K q b v f t ω ≤
        reading (WalshLine.integral W T) D' K' q' b' v' f t ω := by
    obtain ⟨k,hk,hx⟩ := white_subseq (q:=q) h hq hd hD hb hu hv hf hm ht n (k:=id) strictMono_id
    obtain ⟨l,hl,hy⟩ := white_subseq (q:=q') h hq hd' hD' hb' hu' hv' hf hm ht m hk
    filter_upwards [hx,hy,ae_all_iff.mpr ho] with ω ha hb₁ hc hn hm'
    have hx' := (ha hn).comp hl.tendsto_atTop
    exact ⟨ge_of_tendsto hx' (Eventually.of_forall fun i => (hc (k (l i))).1),
      le_of_tendsto_of_tendsto hx' (hb₁ hm') (Eventually.of_forall fun i => (hc (k (l i))).2)⟩
  filter_upwards [layer_cover hv.1,layer_cover hv'.1,ae_all_iff.mpr
    (fun n => ae_all_iff.mpr (pair n))] with ω hl hr hh
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  exact hh n m hn hm


end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.transfer_fields
#print axioms OrderChain.StabilityB.transfer_read
