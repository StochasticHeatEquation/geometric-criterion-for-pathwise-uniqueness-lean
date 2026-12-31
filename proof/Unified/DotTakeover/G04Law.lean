import Unified.DotTakeover.G04Trace
import Unified.Paths
import Mathlib.Probability.Process.Stopping

open MeasureTheory Real Set Unified
open scoped ENNReal NNReal
noncomputable section
namespace G04.Dual

variable {Ω : Type*}

/-- Physical time at which the trace ends. -/
def endTime (T : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min T ((σ ω).untopD T)

def mass (μ : FiniteMeasure ℝ) := μ.toMeasure.real univ

def pre (V : Paths.Process Ω) (ω : Ω) (s : ℝ) :=
  mass (Function.leftLim (fun t => V t ω) s.toNNReal)

/-- Physical occupation measure; its total mass is the actual stopped dual
clock. The exponent here is α, never the index of the dual jump law. -/
def occ (α : ℝ) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    Measure (ℝ × ℝ) :=
  ((volume.prod volume).restrict ((Ioc (0:ℝ) (endTime T σ ω : ℝ)) ×ˢ univ)).withDensity
    fun p => ENNReal.ofReal ((v p.1.toNNReal ω p.2 : ℝ) ^ α)

def marginal (η : Measure (ℝ × ℝ)) := η.map Prod.fst

variable {α : ℝ} {v : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

theorem occ_ae (ω : Ω) :
    ∀ᵐ x ∂occ α v σ T ω, x.1 ∈ Ioc (0:ℝ) (endTime T σ ω : ℝ) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  exact hp.1

theorem marginal_noAtoms (ω : Ω) : NullSingletonClass (marginal (occ α v σ T ω)) := by
  constructor
  intro x
  rw [marginal,Measure.map_apply measurable_fst (measurableSet_singleton x)]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply ((measurableSet_singleton x).preimage measurable_fst)]
  apply measure_mono_null inter_subset_left
  rw [show (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {x} = {x} ×ˢ (univ : Set ℝ) by ext p; simp]
  rw [Measure.prod_prod, measure_singleton, zero_mul]

theorem marginal_live (ω : Ω) : (marginal (occ α v σ T ω)).restrict
    (Ioc (0:ℝ) (endTime T σ ω : ℝ)) = marginal (occ α v σ T ω) := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioc).mpr (occ_ae ω)

/-- A Borel test of pre-mass, time, space. -/
abbrev Test := ℝ → ℝ → ℝ → ℝ

def Good (h : Test) := Measurable (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) ∧
  ∀ m, 0 ≤ m → ∀ s y, h m s y ∈ Icc (0:ℝ) 1

def eval (h : Test) (V : Paths.Process Ω) (ω : Ω) (s y : ℝ) :=
  h (pre V ω s) s y

def useClock (η : Measure (ℝ × ℝ)) (h : ℝ → ℝ → ℝ) :=
  ∫ x, h x.1 x.2 ∂η

def flat : Test := fun _ _ _ => 1
def damping : Test := fun m _ _ => exp (-m)
theorem flat_good : Good flat := ⟨measurable_const,fun _ _ _ _ => ⟨zero_le_one,le_rfl⟩⟩
theorem damping_good : Good damping :=
  ⟨by unfold damping; fun_prop,fun m hm _ _ =>
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm)⟩⟩

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {V : Paths.Process Ω} {μ : FiniteMeasure ℝ} {b : Branch} {γ ε B L : ℝ}
  {J : Ω → List Hit}

/-- The raw finite-horizon input. 'rate' is the compensation formula for
the jumps of the SAME trace at physical rate v^α ds dy b.rate. No
expectation estimate for mass, clock, exponential or heat is requested. -/
structure Stopped (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (μ : FiniteMeasure ℝ)
    (V : Paths.Process Ω) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0)
    (J : Ω → List Hit) (α γ : ℝ) (b : Branch) (ε L B : ℝ) (T : ℝ≥0) : Prop where
  alpha : 1 < α ∧ α ≤ 2
  gamma : 1 / α ≤ γ ∧ γ < 1
  index : b.index = α * γ
  eps : 0 < ε ∧ ε ≤ 1
  level : 1 + mass μ < L
  budget : 0 < B
  start : ∀ᵐ ω ∂P, V 0 ω = μ
  adapted : Adapted F V
  predictable : Paths.PredictableField F.predictable v
  paths : ∀ᵐ ω ∂P, IsCadlag (fun t => V t ω)
  stopping : IsStoppingTime F σ
  mass_meas : ∀ᵐ ω ∂P, Measurable (pre V ω)
  cap : ∀ᵐ ω ∂P, occ α v σ T ω univ ≤ ENNReal.ofReal B
  below : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0:ℝ) (endTime T σ ω : ℝ), pre V ω s ≤ L
  hit : ∀ᵐ ω ∂P, σ ω ≤ T → L ≤ mass (V (endTime T σ ω) ω) ∨
    B ≤ (occ α v σ T ω).real univ
  marks : ∀ᵐ ω ∂P, ∀ i ∈ J ω, ε ≤ i.z ∧ b.index > 1
  arcs : ∀ᵐ ω ∂P, Trace (marginal (occ α v σ T ω)) (pre V ω) (b.drift ε)
    (endTime T σ ω) (mass (V (endTime T σ ω) ω)) 0 (mass μ) (J ω)
  rate : ∀ (h : Test), Good h → ∀ k : ℝ → ℝ, Measurable k → Integrable k (b.rate ε) →
    AEStronglyMeasurable (fun ω => useClock (occ α v σ T ω) (eval h V ω)) P ∧
    Integrable (fun ω => pay (eval h V ω) k (J ω)) P ∧
    (∫ ω, pay (eval h V ω) k (J ω) ∂P) =
      (∫ z, k z ∂b.rate ε) * (∫ ω, useClock (occ α v σ T ω) (eval h V ω) ∂P)

namespace Stopped
variable (q : Stopped P F μ V v σ J α γ b ε L B T)
include q

theorem occ_fin : ∀ᵐ ω ∂P, IsFiniteMeasure (occ α v σ T ω) :=
  q.cap.mono fun _ h => ⟨h.trans_lt ENNReal.ofReal_lt_top⟩

theorem path_balance :
    ∀ᵐ ω ∂P, mass (V (endTime T σ ω) ω) = mass μ - b.drift ε *
      (occ α v σ T ω).real univ + pay one id (J ω) := by
  filter_upwards [q.arcs,q.occ_fin] with ω hr hω
  let : IsFiniteMeasure (occ α v σ T ω) := hω
  let : IsFiniteMeasure (marginal (occ α v σ T ω)) := by unfold marginal; infer_instance
  have H := hr.balance
  rw [← measureReal_restrict_apply_univ, marginal_live, marginal, Measure.real_def,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at H
  exact H

theorem path_exponential :
    ∀ᵐ ω ∂P, exp (-mass (V (endTime T σ ω) ω)) =
      exp (-mass μ) + b.drift ε * useClock (occ α v σ T ω) (eval damping V ω) -
        pay (eval damping V ω) loss (J ω) := by
  filter_upwards [q.arcs,q.occ_fin,q.mass_meas] with ω hr hω hp
  let : IsFiniteMeasure (occ α v σ T ω) := hω
  let : IsFiniteMeasure (marginal (occ α v σ T ω)) := by unfold marginal; infer_instance
  let : NullSingletonClass (marginal (occ α v σ T ω)) := marginal_noAtoms ω
  have hi : Integrable (fun s => exp (-pre V ω s)) (marginal (occ α v σ T ω)) := by
    apply (integrable_const (1:ℝ)).mono' hp.neg.exp.aestronglyMeasurable
    filter_upwards with s
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
  have H := hr.exponential hi
  rw [marginal_live, marginal, integral_map (f:=fun s => exp (-pre V ω s)) measurable_fst.aemeasurable
    hp.neg.exp.aestronglyMeasurable] at H
  exact H

theorem occ_bounds {h : Test} (hg : Good h) :
    ∀ᵐ ω ∂P, useClock (occ α v σ T ω) (eval h V ω) ∈ Icc (0:ℝ) B := by
  filter_upwards [q.occ_fin,q.cap,q.mass_meas] with ω hω hb hp
  let : IsFiniteMeasure (occ α v σ T ω) := hω
  have hm : Measurable (fun x : ℝ × ℝ => eval h V ω x.1 x.2) :=
    hg.1.comp ((hp.comp measurable_fst).prodMk measurable_id)
  have hi : Integrable (fun x : ℝ × ℝ => eval h V ω x.1 x.2) (occ α v σ T ω) := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    have H := hg.2 (pre V ω x.1) measureReal_nonneg x.1 x.2
    rw [eval,Real.norm_of_nonneg H.1]
    exact H.2
  refine ⟨integral_nonneg fun x => (hg.2 _ measureReal_nonneg x.1 x.2).1, ?_⟩
  refine (integral_mono hi (integrable_const (1:ℝ))
    (fun x => (hg.2 _ measureReal_nonneg x.1 x.2).2)).trans ?_
  rw [integral_const, smul_eq_mul, mul_one, Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal q.budget.le)

variable [IsProbabilityMeasure P]

theorem use_int {h : Test} (hg : Good h) :
    Integrable (fun ω => useClock (occ α v σ T ω) (eval h V ω)) P := by
  apply (integrable_const B).mono' (q.rate h hg id measurable_id (b.first q.eps.1).1).1
  filter_upwards [q.occ_bounds hg] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

omit q [IsProbabilityMeasure P] mΩ in
theorem clock_val (ω : Ω) :
    useClock (occ α v σ T ω) (eval flat V ω) = (occ α v σ T ω).real univ := by
  simp [useClock,eval,flat]

theorem clock_int : Integrable (fun ω => (occ α v σ T ω).real univ) P := by
  simpa only [clock_val] using q.use_int flat_good

end Stopped
end G04.Dual
#print axioms G04.Dual.Stopped.path_balance
#print axioms G04.Dual.Stopped.path_exponential
#print axioms G04.Dual.Stopped.occ_bounds
#print axioms G04.Dual.Stopped.clock_int
