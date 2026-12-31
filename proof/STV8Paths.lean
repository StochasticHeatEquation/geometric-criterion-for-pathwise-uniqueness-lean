import STV8Stop

/-! The data here are the actual fields and adapted processes on a usual
filtered space. A single null set suffices to form the complete path pair. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

open G23.JointLaw (path)
open Couple (shifted testField markTest)

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {C₀ : Set Ω}
    {ν₀ : Ω → State} {d : Ω → ℝ} {π₀ : Ω → Measure ℝ}
    {J : ℕ} {c C k α γ ξ : ℝ} {U : Set ℝ}

def gap (X Y : Paths.Process Ω) (t : ℝ≥0) (w : Ω) := massDifference X Y w t
def initialGap (X Y : Paths.Process Ω) (w : Ω) :=
  (X 0 w).toMeasure - (Y 0 w).toMeasure
def record (X Y : Paths.Process Ω) (w : Ω) : Pair := (path 0 X w,path 0 Y w)

def MeasOnStart {T : Type*} [MeasurableSpace T]
    (F : Filtration ℝ≥0 m) (C₀ : Set Ω) (x : Ω → T) :=
  ∀ V, MeasurableSet V → MeasurableSet[F 0] (C₀ ∩ x ⁻¹' V)

/-- The fourth moment is a single bound on the nonnegative integral.
In particular the Bochner integral cannot default to zero at infinity. -/
structure Starts (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (C₀ : Set Ω) (ν₀ : Ω → State) (d : Ω → ℝ) (π₀ : Ω → Measure ℝ)
    (J : ℕ) (c C k : ℝ) : Prop where
  startEvent : MeasurableSet[F 0] C₀
  lowerMeas : MeasOnStart F C₀ ν₀
  massMeas : MeasOnStart F C₀ d
  probMeas : MeasOnStart F C₀ π₀
  outside : ∀ᵐ w ∂P, w ∉ C₀ → d w = 0 ∧ ∀ t, X t w = 0 ∧ Y t w = 0
  inside : ∀ᵐ w ∂P, w ∈ C₀ →
    Y 0 w = ν₀ w ∧ (X 0 w).toMeasure = (ν₀ w).toMeasure + ENNReal.ofReal (d w) • π₀ w ∧
    IsProbabilityMeasure (π₀ w) ∧
    c * (s J)^(k+1/2) ≤ d w ∧ d w ≤ C * (s J)^(k+1/2) ∧
    (∫⁻ x, ENNReal.ofReal (x^4) ∂π₀ w) ≤ ENNReal.ofReal (C*(s J)^2) ∧
    ∀ l ∈ Icc (s J) 1, (∫ x, heatKernel (100*l) (0-x) ∂(ν₀ w).toMeasure) ≤ C*l^k

theorem fourth_finite {π : Measure ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : (∫⁻ x, ENNReal.ofReal (x^4) ∂π) ≤ ENNReal.ofReal b) :
    Integrable (fun x => x^4) π ∧ (∫ x, x^4 ∂π) ≤ b := by
  have hn : 0 ≤ᵐ[π] (fun x : ℝ => x^4) := ae_of_all _ fun x => show 0 ≤ x^4 by positivity
  have hm : AEStronglyMeasurable (fun x : ℝ => x^4) π :=
    (measurable_id.pow_const 4).aestronglyMeasurable
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (hf.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq (ENNReal.toReal_ofReal hb)

theorem state_gap {x y : State} {b : ℝ} {π : Measure ℝ} [IsProbabilityMeasure π]
    (hb : 0 < b) (he : x.toMeasure = y.toMeasure + ENNReal.ofReal b • π) :
    (x.mass : ℝ) - (y.mass : ℝ) = b := by
  have hm := congrArg (fun ν : Measure ℝ => (ν univ).toReal) he
  simp only [add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one,
    ENNReal.toReal_add (measure_ne_top y.toMeasure univ) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hb.le] at hm
  exact sub_eq_iff_eq_add.mpr (hm.trans (add_comm _ _))

theorem Starts.mass (h : Starts P F X Y C₀ ν₀ d π₀ J c C k) (hc : 0 < c) :
    gap X Y 0 =ᵐ[P] d := by
  filter_upwards [h.inside,h.outside] with w hi ho
  by_cases hw : w ∈ C₀
  · obtain ⟨hy,hx,hπ,hl,_⟩ := hi hw
    have hd := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (s_pos J) _)) hl
    rw [← hy] at hx
    exact state_gap hd hx
  · obtain ⟨hd,hxy⟩ := ho hw
    simp only [gap,massDifference,(hxy 0).1,(hxy 0).2,hd,sub_self]

theorem Starts.bounds (h : Starts P F X Y C₀ ν₀ d π₀ J c C k) (hc : 0 < c) (hC : c ≤ C) :
    ∀ᵐ w ∂P, w ∈ C₀ →
      admissibleStart c C k J (X 0 w) (Y 0 w) (gap X Y 0 w) (π₀ w) := by
  filter_upwards [h.inside,h.mass hc] with w hi he hw
  obtain ⟨hy,hx,hπ,hl,hu,h4,hp⟩ := hi hw
  obtain ⟨hint,hm⟩ := fourth_finite (mul_nonneg (hc.le.trans hC) (sq_nonneg _)) h4
  rw [he,hy]
  exact ⟨lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (s_pos J) _)) hl,
    hπ,hx,hl,hu,hint,hm,hp⟩

theorem Starts.difference (h : Starts P F X Y C₀ ν₀ d π₀ J c C k) :
    ∀ᵐ w ∂P, w ∈ C₀ → initialGap X Y w = ENNReal.ofReal (d w) • π₀ w := by
  filter_upwards [h.inside] with w hi hw
  obtain ⟨hy,hx,_⟩ := hi hw
  rw [initialGap,hy,hx,add_comm,Measure.add_sub_cancel]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- Test against the shifted coefficient on the actual noise. The
initial measure in the tested identities is allowed to be random. -/
def RandomEquation (D : ClockRoot.Driver P F α) (b : ℝ → ℝ → ℝ)
    (X : Paths.Process Ω) (p : Paths.Field Ω) : Prop :=
  match D with
  | .white W => ∀ f, Gaussian.IsTest f →
      ∃ (hp : SheTheorem.PredictableField F (testField b p f))
        (hl : LocallySquareIntegrable P (testField b p f)),
      Shift.Dynamics P (X 0) X f (fun t w => Real.sqrt 2 * localIntegral W hp hl t w)
  | .marked N => ∀ f, Gaussian.IsTest f → ∃ I, Stable.Compensated N (markTest b p f) I ∧
      Shift.Dynamics P (X 0) X f I

structure DrivenPair (D : ClockRoot.Driver P F α) (U : Set ℝ) (ξ γ : ℝ)
    (X Y : Paths.Process Ω) (p q : Paths.Field Ω) : Prop where
  upper : Shift.RandomPaths P F α (X 0) X p
  lower : Shift.RandomPaths P F α (Y 0) Y q
  eqX : RandomEquation D (shifted U ξ γ) X p
  eqY : RandomEquation D (shifted U ξ γ) Y q
  order : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w).toMeasure ≤ (X t w).toMeasure
  martingale : MartingaleTo P F (gap X Y) 2

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem record_one {p : Paths.Field Ω} (h : Shift.RandomPaths P F α (X 0) X p) :
    Measurable (path 0 X) := by
  classical
  have he : MeasurableSet {w | IsCadlag (fun t => X t w)} := by
    apply MeasurableSet.of_compl
    exact F.le 0 _ (Filtration.IsComplete.measurableSet_of_null
      (𝓕:=F) (μ:=P) (ae_iff.mp h.cadlag) 0)
  have ht (t : ℝ≥0) : Measurable (fun w => (path 0 X w).val t) := by
    have e : (fun w => (path 0 X w).val t) =
        (fun w => if IsCadlag (fun s => X s w) then X t w else 0) := by
      funext w
      by_cases hw : IsCadlag (fun s => X s w) <;> simp [path,hw]
    rw [e]
    exact Measurable.ite he ((h.adapted t).mono (F.le t) le_rfl) measurable_const
  exact (measurable_pi_iff.mpr ht).subtype_mk (h := fun w => (path 0 X w).property)

variable {D : ClockRoot.Driver P F α} {p q : Paths.Field Ω}

theorem DrivenPair.record_meas (h : DrivenPair D U ξ γ X Y p q) :
    Measurable (record X Y) :=
  (record_one h.upper).prodMk (record_one h.lower)

theorem DrivenPair.agrees (h : DrivenPair D U ξ γ X Y p q) :
    ∀ᵐ w ∂P, ∀ t, process (record X Y) t w = gap X Y t w := by
  filter_upwards [h.upper.cadlag,h.lower.cadlag] with w hx hy t
  simp [process,diff,record,path,hx,hy,gap,massDifference]

theorem DrivenPair.right (h : DrivenPair D U ξ γ X Y p q) (r : ℝ≥0) :
    RC P (gap X Y) r := by
  filter_upwards [h.agrees] with w hw t _
  change ContinuousWithinAt (fun t => gap X Y t w) _ _
  simp_rw [← hw]
  exact diff_rc _ t

theorem DrivenPair.nonneg (h : DrivenPair D U ξ γ X Y p q) {t : ℝ≥0} (ht : t ≤ 2) :
    0 ≤ᵐ[P] gap X Y t := by
  filter_upwards [h.order] with w hw
  change 0 ≤ ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
  apply sub_nonneg.mpr
  apply NNReal.coe_le_coe.mpr
  rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
  exact hw t ht univ

end DS5.Success.V8

