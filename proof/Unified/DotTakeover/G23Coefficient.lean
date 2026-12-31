import Unified.DotTakeover.G23Applications
import Unified.Local16.RegBoundsEnergy

/-! Component coefficient-field-convergence.  Slab n is Q_(n+1).
The first projection contains all input fields and the entire real array.
The second projection is determined on every slab by the formula below. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology Unified Unified.Local16
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
namespace G23.Coefficient
open G23.Fields

structure Parameters where
  a : ℝ
  γ : ℝ
  ok : RootAux.Admissible a γ

namespace Parameters
variable (r : Parameters)

def p := ENNReal.ofReal r.a
def q := ENNReal.ofReal (r.γ * r.a)

scoped instance pFact : Fact (1 ≤ r.p) := ⟨ENNReal.one_le_ofReal.mpr r.ok.lower.le⟩
scoped instance qFact : Fact (1 ≤ r.q) := ⟨ENNReal.one_le_ofReal.mpr r.ok.low⟩

theorem pReal : r.p.toReal = r.a :=
  ENNReal.toReal_ofReal (zero_le_one.trans r.ok.lower.le)
theorem qReal : r.q.toReal = r.γ * r.a :=
  ENNReal.toReal_ofReal (zero_le_one.trans r.ok.low)
theorem lo : 1 ≤ r.q.toReal := r.qReal.symm ▸ r.ok.low
theorem hi : r.q.toReal ≤ 2 := r.qReal.symm ▸ r.ok.high
theorem qt : r.q ≠ ∞ := ENNReal.ofReal_ne_top
theorem pt : r.p ≠ ∞ := ENNReal.ofReal_ne_top
theorem expEq : r.q = r.p * ENNReal.ofReal r.γ := by
  rw [q,p,mul_comm r.γ,ENNReal.ofReal_mul (zero_le_one.trans r.ok.lower.le)]

def coeff : Scheme r.a → G23.Coeff r.γ
  | .power => power r.ok.pos r.ok.sub.le
  | .regularized _ hξ _ hA _ _ => regular r.ok.pos r.ok.sub.le hξ.le hA.measurableSet

open Classical in
def formula (s : Scheme r.a) (y z : ℝ) : ℝ :=
  match s with
  | .power => (max 0 z)^r.γ
  | .regularized ξ _ A _ _ _ =>
    A.indicator (fun _ => (max 0 z + ξ)^r.γ - ξ^r.γ) y

theorem field_eq (s : Scheme r.a) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (r.coeff s).field Prod.snd f z = r.formula s z.2 (f z) := by
  cases s with
  | power => exact power_field r.ok.pos r.ok.sub.le Prod.snd f z
  | regularized ξ hξ A hA hb hf => exact regular_field r.ok.pos r.ok.sub.le hξ.le hA.measurableSet Prod.snd f z

def applyField (s : Scheme r.a) (x : E slabs) : F slabs r.p :=
  act r.lo r.hi r.qt r.ok.pos r.expEq measurable_snd (r.coeff s) x

theorem representative (s : Scheme r.a) (x : E slabs) (T : ℕ) (f : ℝ × ℝ → ℝ)
    (hf : ⇑(x.val T).1 =ᵐ[slabs T] f) :
    ⇑((r.applyField s x).val T) =ᵐ[slabs T] (fun z => r.formula s z.2 (f z)) := by
  refine ((r.coeff s).lift_ae r.ok.pos r.expEq measurable_snd
    (restrictJ r.lo r.hi r.qt T x)).trans ?_
  filter_upwards [(restrictJ_ae r.lo r.hi r.qt T x).trans hf] with z hz
  rw [r.field_eq,hz]

variable {m : ℕ}
def append (s : Scheme r.a) (x : Observed slabs m) : Extended slabs m r.p :=
  (x,fun i => r.applyField s (x.1 i))

theorem append_continuous (s : Scheme r.a) :
    Continuous (r.append (m := m) s) :=
  continuous_append r.lo r.hi r.qt r.ok.pos r.expEq measurable_snd r.pt (r.coeff s)

theorem append_formula (s : Scheme r.a) (x : Observed slabs m) :
    (r.append s x).1 = x ∧ ∀ i T (f : ℝ × ℝ → ℝ), ⇑((x.1 i).val T).1 =ᵐ[slabs T] f →
    ⇑(((r.append s x).2 i).val T) =ᵐ[slabs T] (fun z => r.formula s z.2 (f z)) :=
  ⟨rfl,fun i T f => r.representative s (x.1 i) T f⟩

scoped instance obsMeas (n : ℕ) : MeasurableSpace (Observed slabs n) := borel _
scoped instance obsBorel (n : ℕ) : BorelSpace (Observed slabs n) := ⟨rfl⟩
scoped instance extMeas (n : ℕ) : MeasurableSpace (Extended slabs n r.p) := borel _
scoped instance extBorel (n : ℕ) : BorelSpace (Extended slabs n r.p) := ⟨rfl⟩

/-- No nesting or monotonicity of the windows or shifts is required. -/
inductive Regime : (ℕ → Scheme r.a) → Scheme r.a → Prop where
  | fixed (s : Scheme r.a) (h : s ≠ .power) : Regime (fun _ => s) s
  | exhausting (ξ : ℕ → ℝ) (hξ : ∀ n, 0 < ξ n) (A : ℕ → Set ℝ)
      (interval : ∀ n, OrdConnected (A n))
      (bounded : ∀ n, r.a < 2 → Bornology.IsBounded (A n))
      (full : ∀ n, r.a = 2 → A n = univ)
      (zero : Tendsto ξ atTop (𝓝 0))
      (ex : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Icc (-R) R ⊆ A n) :
      Regime (fun n => .regularized (ξ n) (hξ n) (A n) (interval n)
        (bounded n) (full n)) .power

/-- Law formulation permits unrelated underlying probability spaces. The
positive part makes the result valid even for signed input representatives. -/
theorem coefficient_field_convergence {s : ℕ → Scheme r.a} {b : Scheme r.a}
    (regime : r.Regime s b) {ν : ℕ → ProbabilityMeasure (Observed slabs m)}
    {π : ProbabilityMeasure (Observed slabs m)} (law : Tendsto ν atTop (𝓝 π)) :
    Tendsto (fun n => (ν n).map (r.append (s n))) atTop (𝓝 (π.map (r.append b))) := by
  cases regime with
  | fixed => exact ((ProbabilityMeasure.continuous_map (r.append_continuous b)).tendsto π).comp law
  | exhausting ξ hξ A ha hb hf h0 ex =>
    exact exhausting_fields r.lo r.hi r.qt r.ok.pos r.ok.sub.le r.expEq r.pt law hξ h0
      (fun n => (ha n).measurableSet) ex


/-- Random variables on arbitrary spaces, with the actual appended variables
inside a single push-forward. -/
theorem append_map {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {Y : Ω → Observed slabs m} (hY : AEMeasurable Y P) (s : Scheme r.a) :
    (P.map Y).map (r.append s) = P.map (fun ω => r.append s (Y ω)) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact AEMeasurable.map_map_of_aemeasurable (r.append_continuous s).measurable.aemeasurable hY

theorem joint_convergence {s : ℕ → Scheme r.a} {b : Scheme r.a}
    (regime : r.Regime s b)
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] (Pn : ∀ n, ProbabilityMeasure (Ωn n))
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (Yn : ∀ n, Ωn n → Observed slabs m) (Y : Ω → Observed slabs m)
    (hYn : ∀ n, AEMeasurable (Yn n) (Pn n)) (hY : AEMeasurable Y P)
    (law : Tendsto (fun n => (Pn n).map (Yn n)) atTop (𝓝 (P.map Y))) :
    Tendsto (fun n => (Pn n).map (fun ω => r.append (s n) (Yn n ω))) atTop
      (𝓝 (P.map (fun ω => r.append b (Y ω)))) := by
  have h := r.coefficient_field_convergence regime law
  simp_rw [r.append_map _ hY,fun n => r.append_map _ (hYn n)] at h
  exact h

/-! Identification on the original space with the actual (not clipped)
coefficient of the white or marked weak equation. -/
variable {Ω : Type*}

theorem actual_formula (s : Scheme r.a) (u : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ) :
    r.formula s z.2 (ClockRoot.realField u ω z) =
      ClockRoot.realField (amplitude s r.γ u) ω z := by
  have hx : 0 ≤ ClockRoot.realField u ω z := NNReal.coe_nonneg _
  cases s with
  | power =>
    rw [formula,max_eq_right hx]
    exact (Real.coe_toNNReal _ (Real.rpow_nonneg hx r.γ)).symm
  | regularized ξ hξ A hA hb hf =>
    have hn := sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left hx) r.ok.pos.le)
    rw [formula,max_eq_right hx]
    by_cases hy : z.2 ∈ A
    · rw [indicator_of_mem hy]
      simp only [ClockRoot.realField,amplitude,ite_eq_left hy]
      exact (Real.coe_toNNReal _ hn).symm
    · simp [hy,ClockRoot.realField,amplitude]

theorem slab_eq (T : ℕ) :
    slabs T = (volume : Measure (ℝ × ℝ)).restrict (RegularizedBounds.strip ((T:ℝ≥0)+1)) := by
  have h : {z : ℝ × ℝ | z.1 ∈ Ioo 0 ((T:ℝ)+1)} =
      RegularizedBounds.strip ((T:ℝ≥0)+1) := by
    ext z
    simp [RegularizedBounds.strip,ClockRoot.strip]
  rw [slabs,h]

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {u : Paths.Field Ω} {B : ℝ≥0} {s : Scheme r.a}

theorem of_energy (hu : Paths.PredictableField ℱ.predictable u)
    (en : RegularizedBounds.Energy P r.a r.γ u (amplitude s r.γ u) B) :
    ∀ᵐ ω ∂P, ∃ x : E slabs, ∀ T : ℕ,
      ⇑(x.val T).1 =ᵐ[slabs T] ClockRoot.realField u ω ∧
      ⇑(x.val T).2 =ᵐ[slabs T] ClockRoot.realField u ω ∧
      ⇑((r.applyField s x).val T) =ᵐ[slabs T] ClockRoot.realField (amplitude s r.γ u) ω := by
  filter_upwards [en.paths] with ω hω
  have h1 (T : ℕ) : MemLp (ClockRoot.realField u ω) 1 (slabs T) := by
    rw [slab_eq,memLp_one_iff_integrable]
    exact (hω _).2.2
  have h2 (T : ℕ) : MemLp (ClockRoot.realField u ω) 2 (slabs T) := by
    rw [slab_eq]
    exact (hω _).2.1
  let x : E slabs := ⟨fun T => ((h1 T).toLp _,(h2 T).toLp _),
    _,ClockRoot.realField_meas hu ω,fun T => ⟨(h1 T).coeFn_toLp,(h2 T).coeFn_toLp⟩⟩
  refine ⟨x,fun T => ⟨(h1 T).coeFn_toLp,(h2 T).coeFn_toLp,?_⟩⟩
  exact (r.representative s x T _ (h1 T).coeFn_toLp).trans
    (Eventually.of_forall (r.actual_formula s u ω))


/-- The original equation supplies all hypotheses of the energy bridge,
including the mass budget, also for the zero initial measure. -/
theorem energy_of_equation [IsProbabilityMeasure P] [ℱ.IsComplete P] [ℱ.IsRightContinuous]
    {a γ : ℝ} (ha : RootAux.Admissible a γ) {d : ClockRoot.Driver P ℱ a} {c : Scheme a}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} (h : d.Equation c γ μ X u) :
    RegularizedBounds.Energy P a γ u (amplitude c γ u) μ.mass := by
  apply RegularizedBounds.energy ha le_rfl h
  cases d with
  | white W =>
    change ClockRoot.WhiteEquation W c γ μ X u at h
    exact RegularizedBounds.white_budget h.choose (Gaussian.root_input W h)
  | marked D =>
    change ClockRoot.MarkedEquation D c γ μ X u at h
    exact RegularizedBounds.jump_budget h.choose (Stable.root_input h)

theorem of_equation [IsProbabilityMeasure P] [ℱ.IsComplete P] [ℱ.IsRightContinuous]
    {d : ClockRoot.Driver P ℱ r.a} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    (h : d.Equation s r.γ μ X u) :
    ∀ᵐ ω ∂P, ∃ x : E slabs, ∀ T : ℕ,
      ⇑(x.val T).1 =ᵐ[slabs T] ClockRoot.realField u ω ∧
      ⇑(x.val T).2 =ᵐ[slabs T] ClockRoot.realField u ω ∧
      ⇑((r.applyField s x).val T) =ᵐ[slabs T] ClockRoot.realField (amplitude s r.γ u) ω :=
  r.of_energy (ClockRoot.original h 0).1 (energy_of_equation r.ok h)

end Parameters
end G23.Coefficient
