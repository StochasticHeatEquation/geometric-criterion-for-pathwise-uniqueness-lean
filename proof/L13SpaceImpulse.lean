import L13FamilyRead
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

lemma lift_convergence {w₀ : ScalarField Ω} {k : ℕ → ℕ} {n : ℕ} {ω : Ω} {p : Plane}
    (hw : layer T w₀ n ω = T) (ht : p.1.toNNReal ≤ T)
    (he : Tendsto (fun i => scaled η
      (onD D (diffAt (layer T w₀ n) (U (k i)) v)) (ω,p)) atTop (𝓝 0)) :
    Tendsto (fun i => slice (onD D (U (k i))) ω p) atTop (𝓝 (slice (onD D v) ω p)) := by
  by_cases hp : p.2 ∈ D
  · have hl := (he.div_const (w (η/2) p)).add_const (slice v ω p)
    simpa only [scaled,slice,onD,indicator_of_mem hp,diffAt,liftTime,WithTop.coe_le_coe,
      hw,ite_eq_left ht,Pi.sub_apply,mul_div_cancel_left₀ _ (wp _ _).ne',zero_div,
      zero_add,sub_add_cancel] using hl
  simp only [slice,onD,indicator_of_notMem hp,tendsto_const_nhds]


theorem Family.space_time (a : Family B D A b d hδ I v U)
    (a' : Family B D' A' b' d' hδ' J v' U')
    (ha : ScalarAdapted B) (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (ho : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D (U k)) ω p ∧
      slice (onD D (U k)) ω p ≤ slice (onD D' (U' k)) ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D v) ω p ∧ slice (onD D v) ω p ≤ slice (onD D' v') ω p := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  obtain ⟨η,hη,hr⟩ := half_level B.a L
  obtain ⟨ξ,hξ,hq'⟩ := half_level B.a L'
  have H n := a.in_measure ha hD hb hη hr n
  have H' n := a'.in_measure ha hD' hb' hξ hq' n
  have pair (n m : ℕ) : ∀ᵐ ω ∂P, layer T (base hδ I) n ω = T → layer T (base hδ' J) m ω = T →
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
    have hx' := (lift_convergence (D:=D) (U:=U) (η:=η) (k:=k) hn hp hx).comp
      hl.tendsto_atTop
    have hy' := lift_convergence (D:=D') (U:=U') (η:=ξ) (k:=k ∘ l) hm hp hy
    exact ⟨ge_of_tendsto hx' (Eventually.of_forall fun i => (hz (k (l i))).1),
      le_of_tendsto_of_tendsto hx' hy' (Eventually.of_forall fun i => (hz (k (l i))).2)⟩
  filter_upwards [layer_cover (base_mem hδ T I P),layer_cover (base_mem hδ' T J P),ae_all_iff.mpr
    (fun n => ae_all_iff.mpr (pair n))] with ω hl hr hh
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  exact hh n m hn hm


end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Family.space_time
