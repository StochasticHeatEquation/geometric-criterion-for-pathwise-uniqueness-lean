import L13WhiteFinite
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


open OrderChain.Borel (trunc trunc_meas trunc_le trunc_event trunc_mem row_limit)
open OrderChain.Spread (obs dual)
variable {s : ℝ≥0}

open OrderChain.Borel (sq_limit scalar_fixed)
variable {q q' : (ℝ → ℝ) → Ω → ℝ}
def ReadLimit (P : Measure Ω) (q : (ℝ → ℝ) → Ω → ℝ) (f : ℝ → ℝ) :=
  ∀ᵐ ω ∂P, Tendsto (fun k => q (trunc f k) ω) atTop (𝓝 (q f ω))

theorem read_subseq (B : Integral P F T) (ha : ScalarAdapted B)
    (hd : KernelDom K) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hv : FieldL2 P F T v) (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (hq : ReadLimit P q f) (ht : t ≤ T) (n : ℕ)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, layer T v n ω = T →
      Tendsto (fun i => reading B D K (q (trunc f (k (l i)))) b v (trunc f (k (l i))) t ω)
        atTop (𝓝 (reading B D K (q f) b v f t ω)) := by
  have hs := layer_stop hv n
  have hp := (hv.stopped (zero_field P F T) hs).pred
  have hfin := cut_bound (P:=P) (T:=T) (fun _ => T) n hp (η:=1) one_pos
  have hl := scalar_fixed B ha (fun j =>
    part_mem hd hD (trunc_meas hf j) (trunc_le hm j) hb hv hs t)
    (part_mem hd hD hf hm hb hv hs t) (sq_limit hd hD hf hm hb hv hs hfin t)
  obtain ⟨l,hl',hL⟩ := (hl.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl',?_⟩
  have h₁ j := part_at B hd hD (trunc_meas hf j) (trunc_le hm j) hb hv hs ht
  have h₂ := part_at B hd hD hf hm hb hv hs ht
  filter_upwards [hL,ae_all_iff.mpr h₁,h₂,hq] with ω hw he he' hq' hω
  have hw' : Tendsto
      (fun i => B.scalar (testField D K (trunc f (k (l i))) t b v) t ω)
      atTop (𝓝 (B.scalar (testField D K f t b v) t ω)) := by
    rw [← he' hω]
    exact hw.congr' (Eventually.of_forall fun i => he _ hω)
  unfold reading
  exact (hq'.comp (hk.tendsto_atTop.comp hl'.tendsto_atTop)).add hw'

theorem all_bounded {D' : Set ℝ} {A' : Heat} {K' : Rows A'}
    {b' : ScalarField Ω} {L' : ℝ} {v' : ScalarField Ω}
    (B : Integral P F T) (ha : ScalarAdapted B)
    (hd : KernelDom K) (hd' : KernelDom K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (hv : FieldL2 P F T v) (hv' : FieldL2 P F T v')
    (ht : t ≤ T) (hq : ReadLimit P q f) (hq' : ReadLimit P q' f)
    (ho : ∀ g : ℝ → ℝ, Measurable g → (∀ y, ‖g y‖ ≤ M) → (∀ y, 0 ≤ g y) →
      MemLp g 2 volume → ∀ᵐ ω ∂P, 0 ≤ reading B D K (q g) b v g t ω ∧
        reading B D K (q g) b v g t ω ≤ reading B D' K' (q' g) b' v' g t ω)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hpos : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂P, 0 ≤ reading B D K (q f) b v f t ω ∧
      reading B D K (q f) b v f t ω ≤ reading B D' K' (q' f) b' v' f t ω := by
  have hord (k) := ho _ (trunc_meas hf k) (trunc_le hm k)
    (fun y => by
      by_cases h : y ∈ Icc (-(k:ℝ)) k
      · simpa [trunc,h] using hpos y
      simp [trunc,h]) (trunc_mem hf hm k)
  have pair (n m : ℕ) : ∀ᵐ ω ∂P, layer T v n ω = T → layer T v' m ω = T →
      0 ≤ reading B D K (q f) b v f t ω ∧
      reading B D K (q f) b v f t ω ≤ reading B D' K' (q' f) b' v' f t ω := by
    obtain ⟨k,hk,hx⟩ := read_subseq B ha hd hD hb hv hf hm hq ht n (k:=id) strictMono_id
    obtain ⟨l,hl,hy⟩ := read_subseq B ha hd' hD' hb' hv' hf hm hq' ht m hk
    filter_upwards [hx,hy,ae_all_iff.mpr hord] with ω ha₁ hb₁ hc hn hm'
    have hx' := (ha₁ hn).comp hl.tendsto_atTop
    exact ⟨ge_of_tendsto hx' (Eventually.of_forall fun i => (hc (k (l i))).1),
      le_of_tendsto_of_tendsto hx' (hb₁ hm') (Eventually.of_forall fun i => (hc (k (l i))).2)⟩
  filter_upwards [layer_cover hv,layer_cover hv',ae_all_iff.mpr
    (fun n => ae_all_iff.mpr (pair n))] with ω hl hr hh
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  exact hh n m hn hm


end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.all_bounded
