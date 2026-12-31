import L13SpaceImpulse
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

def batch (I : Inserts F n) (ω : Ω) (t : ℝ≥0) (f : ℝ → ℝ) :=
  ∑ i, if I.time i ω = (t : Impulse.Time) then ∫ y, f y ∂(I.mass i ω).toMeasure else 0

def echo (δ : Option (ℝ × ℝ)) (I : Inserts F n) (ω : Ω) (t : ℝ≥0) (f : ℝ → ℝ) :=
  ∑ i, if I.time i ω ≤ (t:Impulse.Time) then
    ∫ y, stableTest δ t f ((I.time i ω).untopA,y) ∂(I.mass i ω).toMeasure else 0

def now (t : ℝ≥0) (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) : Impulse.Read := fun r =>
  { toFun := fun μ => if r = (t:Impulse.Time) then ∫ y, f y ∂μ.toMeasure else 0
    map_zero' := by simp only [FiniteMeasure.toMeasure_zero,integral_zero_measure,ite_self]
    map_add' := by
      intro μ ν
      have h (m : FiniteMeasure ℝ) : Integrable f m.toMeasure :=
        Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hm)
      by_cases hr : r = (t:Impulse.Time)
      · simp only [ite_eq_left hr,FiniteMeasure.toMeasure_add,integral_add_measure (h μ) (h ν)]
      simp only [ite_eq_right hr,add_zero] }

theorem batch_order (ho : OrderedImpulses P T I J) (hf : Measurable f)
    (hm : ∀ y, ‖f y‖ ≤ M) (hp : ∀ y, 0 ≤ f y) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, 0 ≤ batch I ω t f ∧ batch I ω t f ≤ batch J ω t f := by
  filter_upwards [Impulse.weighted_order ho] with ω hw
  constructor
  · apply Finset.sum_nonneg
    intro i _
    split
    · exact integral_nonneg hp
    exact le_rfl
  have h₁ (r : Impulse.Time) (hr : (T:Impulse.Time) < r) (μ : FiniteMeasure ℝ) :
      now t hf hm r μ = 0 ∧ now t hf hm r μ = 0 := by
    have hn : r ≠ (t:Impulse.Time) := (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht) hr).ne'
    simp only [now,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ite_eq_right hn,and_self]
  have h₂ (r : Impulse.Time) (_ : r ≤ (T:Impulse.Time)) (μ ν : FiniteMeasure ℝ)
      (h : μ.toMeasure ≤ ν.toMeasure) : now t hf hm r μ ≤ now t hf hm r ν := by
    simp only [now,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    split
    · exact integral_mono_measure h (Eventually.of_forall hp)
        (Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hm))
    exact le_rfl
  simpa only [Impulse.weighted,now,AddMonoidHom.coe_mk,ZeroHom.coe_mk,one_mul,batch]
    using hw (fun _ => 1) _ _ (fun _ => zero_le_one) h₁ h₂

lemma emitted_ae (hδ : ValidDomain δ) (μ : FiniteMeasure ℝ) (r : Impulse.Time) (t : ℝ≥0) :
    ⇑(emitted hδ μ r t) =ᵐ[volume] fun x => early hδ (t,x) r μ := by
  by_cases h : r < (t : Impulse.Time)
  · have h' : r < ((t:ℝ).toNNReal : Impulse.Time) := by rwa [Real.toNNReal_coe]
    simp only [emitted,ite_eq_left h,early_eval,Real.toNNReal_coe]
    exact vector_ae hδ μ (sub_pos.mpr (Impulse.lag_pos h'))
  simp only [emitted,ite_eq_right h,early_eval,Real.toNNReal_coe]
  exact Lp.coeFn_zero ℝ 2 volume

lemma spread_source (hδ : ValidDomain δ) (I : Inserts F n) (ω : Ω) (k : ℕ) (t : ℝ≥0) :
    ⇑(Spatial.source (domProof δ hδ) 0 t (forcing hδ I ω k)) =ᵐ[volume]
      fun y => spread hδ k I ω (t,y) := by
  rw [Spread.duhamel]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun i => emitted_ae hδ (I.mass i ω) (I.time i ω) t,
    ae_all_iff.mpr fun i => Lp.coeFn_smul (Impulse.frac k t (I.time i ω).untopA)
      (emitted hδ (I.mass i ω) (I.time i ω) t)] with y he hs
  unfold spread Impulse.weighted
  apply Finset.sum_congr rfl
  intro i _
  rw [hs,Pi.smul_apply,smul_eq_mul,he]

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.batch_order
#print axioms OrderChain.StabilityB.spread_source
