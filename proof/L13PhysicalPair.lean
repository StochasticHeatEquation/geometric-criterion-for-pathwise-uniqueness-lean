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

lemma prop_before (hδ : ValidDomain δ) (hs : s < t) (f : ℝ → ℝ) (z : ℝ) :
    propTest (spatialDomain δ) (analyticRows δ hδ) f t s z = obs δ f ((t:ℝ)-s) z := by
  rw [propTest,if_neg hs.ne,if_pos hs,← integral_indicator (spatialDomain_meas δ)]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ spatialDomain δ
  · rw [indicator_of_mem hw]
    rfl
  rw [indicator_of_notMem hw,Analytic.kernel_support δ hw,zero_mul]

lemma op_pair (hδ : ValidDomain δ) (hs : s < t) (f : ℝ → ℝ) (h₂ : MemLp f 2 volume) (X : H) :
    ⟪h₂.toLp _,op hδ s t X⟫ =
      ∫ z, X z * stableTest δ t f (s,z) := by
  simp_rw [canonical_test_analytic δ hδ hs]
  change _ = ∫ z, X z * obs δ f ((t:ℝ)-s) z
  rw [← dual hδ (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)) h₂ (Lp.memLp X),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Analytic.formula hδ hs X,h₂.coeFn_toLp] with z hz he
  rw [Real.inner_apply,hz,he]
  simp [obs,mul_comm]

def densityIntegral (δ : Domain) (g : Ω → ℝ → H) (t : ℝ≥0) (f : ℝ → ℝ) (ω : Ω) :=
  ∫ r in Ioc (0:ℝ) (t:ℝ), ∫ z, g ω r z * stableTest δ t f (r.toNNReal,z)

lemma time_le (ht : t ≤ T) :
    volume.restrict (Ioc (0:ℝ) (t:ℝ)) ≤ volume.restrict (Ioc (0:ℝ) (T:ℝ)) :=
  Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)) le_rfl

lemma time_lt (t : ℝ≥0) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (t:ℝ)), r.toNNReal < t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (Real.toNNReal_lt_iff_lt_coe hr.1.le).mpr hr.2

lemma ordinary_state (hδ : ValidDomain δ) (hg : DensityData P F T hδ g y)
    (ht : t ≤ T) (h₂ : MemLp f 2 volume) :
    ordinary hδ g t h₂ =ᵐ[P] densityIntegral δ g t f := by
  filter_upwards [hg.square] with ω hw
  have hi := Spatial.source_mem (domProof δ hδ) hw.1 (hw.2.mono_measure (time_le ht))
  rw [ordinary,Spatial.source,← integral_inner hi]
  apply integral_congr_ae
  filter_upwards [time_lt t] with r hr
  rw [Real.toNNReal_coe]
  exact op_pair hδ hr f h₂ (g ω r)

lemma atom_limit (hδ : ValidDomain δ) (hs : s ≤ t) (hf : Measurable f)
    (hm : ∀ z, ‖f z‖ ≤ M) (ν : FiniteMeasure ℝ) :
    Tendsto (fun k => ∫ z, stableTest δ t (trunc f k) (s,z) ∂ν.toMeasure)
      atTop (𝓝 (∫ z, stableTest δ t f (s,z) ∂ν.toMeasure)) := by
  rcases hs.eq_or_lt with e|h
  · subst s
    simp_rw [canonical_test_zero,integral_indicator (spatialDomain_meas δ)]
    exact tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (trunc_meas hf k).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (trunc_le hm k))
      (ae_of_all _ fun z => tendsto_const_nhds.congr' ((trunc_event f z).mono fun _ e => e.symm))
  simp_rw [canonical_test_analytic δ hδ h]
  change Tendsto (fun k => ∫ z, obs δ (trunc f k) ((t:ℝ)-s) z ∂ν.toMeasure) atTop
    (𝓝 (∫ z, obs δ f ((t:ℝ)-s) z ∂ν.toMeasure))
  simp_rw [← prop_before hδ h]
  exact tendsto_integral_of_dominated_convergence (fun _ => M) (fun k =>
      ((test_meas (analyticRows δ hδ) (trunc_meas hf k) t (spatialDomain δ)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ (test_bound (domProof δ hδ)
      (spatialDomain_meas δ) (trunc_le hm k) t s))
    (ae_of_all _ (row_limit (domProof δ hδ) (spatialDomain_meas δ) hf hm t s))

lemma echo_limit (hδ : ValidDomain δ) (hf : Measurable f)
    (hm : ∀ z, ‖f z‖ ≤ M) (I : Inserts F n) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun k => echo δ I ω t (trunc f k)) atTop (𝓝 (echo δ I ω t f)) := by
  unfold echo
  apply tendsto_finsetSum
  intro i _
  by_cases he : I.time i ω ≤ (t:Impulse.Time)
  · simp only [if_pos he]
    have hl : (I.time i ω).untopA ≤ t := by
      have hi := ne_top_of_lt (he.trans_lt (WithTop.coe_lt_top t))
      rw [WithTop.untopA_eq_untop hi]
      apply WithTop.coe_le_coe.mp
      rwa [WithTop.coe_untop]
    exact atom_limit hδ hl hf hm _
  simp only [if_neg he]
  exact tendsto_const_nhds

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.ordinary_state
#print axioms OrderChain.StabilityB.echo_limit
