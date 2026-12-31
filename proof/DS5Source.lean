import DS5Replace

/-! The actual random source and the tested equation on the unedited driver.
    Neither an independent Poisson input after the change nor a new compensator
    is introduced. -/
noncomputable section
open MeasureTheory Set Filter Unified Unified.Stable
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Edited
open scoped NNReal ENNReal
namespace DS5.First
set_option maxHeartbeats 1800000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) (W : Window a)
  (T : Ω → Ω) (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω)

def source (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
  ENNReal.ofReal (weight D W T A ξ γ u ω) • Measure.dirac (τ D W ω,loc D W ω)

def readSource (S : Ω → Measure (ℝ≥0 × ℝ)) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ p in {p : ℝ≥0 × ℝ | 0 < p.1 ∧ p.1 ≤ t}, f p.2 ∂S ω

variable {D W T A ξ γ u} {C : Set Ω} {w : Ω → ℝ} {X : Paths.Process Ω}
    {μ : FiniteMeasure ℝ}

theorem weight_pos (D : MarkedPRM a P F) (W : Window a) (T : Ω → Ω) (A : Set ℝ)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (u : Paths.Field Ω) (ω : Ω) :
    0 ≤ weight D W T A ξ γ u ω := by
  by_cases h : ω ∈ moved D W T
  · rw [weight,indicator_of_mem h,impulse]
    apply mul_nonneg (sub_nonneg.mpr (le_of_lt (show old D W ω < newMark D W T ω from h)))
    by_cases hA : loc D W ω ∈ A
    · rw [coeff,indicator_of_mem hA]
      exact sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left
        (u (τ D W ω) ω (loc D W ω)).coe_nonneg) hγ)
    · simp [coeff,hA]
  · simp [weight,h]

theorem source_finite (D : MarkedPRM a P F) (W : Window a) (T : Ω → Ω)
    (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :
    IsFiniteMeasure (source D W T A ξ γ u ω) := by
  constructor
  simp [source,Measure.smul_apply,ENNReal.ofReal_lt_top]

theorem source_meas [F.IsComplete P] (D : MarkedPRM a P F) (W : Window a)
    (ht : Measurable T) (ha : OrdConnected A) (ξ γ : ℝ)
    (hu : Paths.PredictableField F.predictable u)
    {B : Set (ℝ≥0 × ℝ)} (hb : MeasurableSet B) :
    Measurable (fun ω => source D W T A ξ γ u ω B) := by
  have hs : Measurable (fun ω => (τ D W ω,loc D W ω)) :=
    (site_meas D W).fst.prodMk (site_meas D W).snd.fst
  have hd : Measurable (fun ω => Measure.dirac (τ D W ω,loc D W ω) B) := by
    simp only [Measure.dirac_apply' _ hb]
    exact (measurable_const.indicator hb).comp hs
  simp only [source,Measure.smul_apply,smul_eq_mul]
  exact (weight_meas D W ht ha ξ γ hu).ennreal_ofReal.mul hd

theorem source_law (ht : QuasiMeasurePreserving T P P) (he : Replaces D W T C w)
    (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω) :
    ∀ᵐ ω ∂P,
      (ω ∉ C → source D W T A ξ γ u ω = 0) ∧
      (ω ∈ C → source D W T A ξ γ u ω =
        ENNReal.ofReal ((w ω - old D W ω) *
          coeff A ξ γ (loc D W ω) (u (τ D W ω) ω (loc D W ω))) •
          Measure.dirac (τ D W ω,loc D W ω)) := by
  obtain ⟨hm,hw,_⟩ := recover ht he
  filter_upwards [hm,hw] with ω hb hn
  constructor
  · intro h
    have h' : ω ∉ moved D W T := mt hb.mpr h
    simp [source,weight,h']
  · intro h
    simp only [source,weight,indicator_of_mem (hb.mp h),impulse,hn h]

/-- The right endpoint t is included. -/
theorem tested (hc : Change D T (moved D W T) (τ D W) (loc D W)
    (old D W) (newMark D W T)) (A : Set ℝ) (hξ : 0 < ξ) (hγ : 0 ≤ γ)
    (u : Paths.Field Ω) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ, ∀ t,
      readSource (source D W T A ξ γ u) f t ω =
      step (moved D W T) (τ D W)
        (fun r => f (loc D W r) * impulse A ξ γ u (τ D W) (loc D W)
          (old D W) (newMark D W T) r) t ω := by
  classical
  filter_upwards [hc] with ω hw
  intro f t
  rw [readSource,source,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (weight_pos D W T A hξ hγ u ω),smul_eq_mul,setIntegral_dirac]
  by_cases h : ω ∈ moved D W T
  · have hpos : 0 < τ D W ω := (hw.2 h).1
    by_cases hh : τ D W ω ≤ t <;> simp [weight,step,h,hpos,hh,mul_comm]
  · simp [weight,step,h]

/-- Fixed-start canonical input with the actual transformed path, old driver,
    and random measure. Bounded density in the manuscript implies the sole
    measure-change premise used here. -/
theorem actual [F.IsComplete P] [F.IsRightContinuous]
    (hf : Canonical D) (hT : Measurable T) (ac : P.map T ≪ P)
    (causal : ∀ t, Measurable[counts D t,counts D t] T)
    (he : Replaces D W T C w) (hξ : 0 < ξ) (ha : OrdConnected A)
    (hb : a.val < 2 → Bornology.IsBounded A) (hu : a.val = 2 → A = univ)
    (h : MarkedPath D (.regularized ξ hξ A ha hb hu) γ μ X u) :
    let V := fun t ω => X t (T ω)
    let v := fun t ω => u t (T ω)
    let S := source D W T A ξ γ u
    Paths.WeakData P F a.val μ V v ∧
    (∀ B, MeasurableSet B → Measurable (fun ω => S ω B)) ∧
    (∀ ω, IsFiniteMeasure (S ω)) ∧
    (∀ᵐ ω ∂P, (ω ∉ C → S ω = 0) ∧ (ω ∈ C →
      S ω = ENNReal.ofReal ((w ω - old D W ω) *
        coeff A ξ γ (loc D W ω) (u (τ D W ω) ω (loc D W ω))) •
        Measure.dirac (τ D W ω,loc D W ω))) ∧
    ∀ f, Gaussian.IsTest f → ∃ J, Compensated D (test A ξ γ v f) J ∧
      Shift.Dynamics P (fun _ => μ) V f (fun t ω => J t ω + readSource S f t ω) := by
  have ht : QuasiMeasurePreserving T P P := ⟨hT.aemeasurable,ac⟩
  have hc := (recover ht he).2.2
  obtain ⟨hv,heq⟩ := marked_source hf ht causal hc hξ ha hb hu h
  have hγ : 0 ≤ γ :=
    (div_nonneg zero_le_one (zero_lt_one.trans a.property.1).le).trans h.range.1
  refine ⟨hv,fun _ hm => source_meas D W hT ha ξ γ h.data.predictable hm,
    source_finite D W T A ξ γ u,source_law ht he A ξ γ u,?_⟩
  intro f hf'
  obtain ⟨J,hJ,hd⟩ := heq f hf'
  refine ⟨J,hJ,?_⟩
  filter_upwards [hd,tested hc A hξ hγ u] with ω hw ht'
  refine ⟨hw.1,?_⟩
  intro t
  rw [ht' f t]
  exact hw.2 t

#print axioms weight_pos
#print axioms source_finite
#print axioms source_meas
#print axioms source_law
#print axioms tested
#print axioms actual
end DS5.First
