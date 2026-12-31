import TerminalRead

/- Change spatial coordinates only after identifying the terminal event.
The state rescaling law is a separate, explicit stochastic hypothesis. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
variable {s T k : ℝ}

theorem focusProfile {ν : FM} {f : ℝ → ℝ≥0} (cf : Continuous f)
    (e : (ν : Measure ℝ) = Paths.densityMeasure f) (hs : 0 < s) (k x : ℝ) :
    ∃ c : ℝ≥0, 0 < c ∧ (focus s k x ν : Measure ℝ) =
      Paths.densityMeasure (fun z => c * f (z*Real.sqrt s + x)) := by
  let r := Real.sqrt s
  let b := s^(-k-1/2)
  have hr : 0 < r := by unfold r; positivity
  have hb : 0 < b := by unfold b; positivity
  let c := ENNReal.ofReal b * ENNReal.ofReal r
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have pc : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hb)
    (ENNReal.ofReal_ne_zero_iff.mpr hr)
  let g := fun z : ℝ => f (z*r+x)
  have mg : Continuous g := by unfold g; fun_prop
  refine ⟨c.toNNReal,ENNReal.toNNReal_pos pc hc,?_⟩
  change ENNReal.ofReal b • (ν : Measure ℝ).map (fun z => (z-x)/r) =
    Paths.densityMeasure (fun z => c.toNNReal * g z)
  rw [e,affineMapDensity hr x cf,smul_smul]
  have e' : (fun z => ((c.toNNReal * g z : ℝ≥0) : ℝ≥0∞)) = c • (fun z => (g z : ℝ≥0∞)) := by
    ext z
    simp only [ENNReal.coe_mul,ENNReal.coe_toNNReal hc,Pi.smul_apply,smul_eq_mul]
  unfold Paths.densityMeasure
  rw [e',withDensity_smul c mg.measurable.coe_nnreal_ennreal]

theorem affineVisits {r : ℝ} (hr : 0 < r) (x : ℝ) (A : ℝ → Prop) :
    (∃ y ∈ Ioo (x-r) (x+r), A y) ↔
    (∃ z ∈ Ioo ((0:ℝ)-1) (0+1), A (z*r+x)) := by
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,e⟩
    refine ⟨(y-x)/r,⟨(lt_div_iff₀ hr).mpr (by linarith),(div_lt_iff₀ hr).mpr (by linarith)⟩,?_⟩
    rwa [div_mul_cancel₀ _ hr.ne',sub_add_cancel]
  rintro ⟨z,⟨hz,hz'⟩,e⟩
  exact ⟨_,⟨by nlinarith [mul_lt_mul_of_pos_right hz hr],
    by nlinarith [mul_lt_mul_of_pos_right hz' hr]⟩,e⟩

theorem hitFocus {ν : FM} {f : ℝ → ℝ≥0} (cf : Continuous f)
    (e : (ν : Measure ℝ) = Paths.densityMeasure f) (hs : 0 < s) (k x : ℝ) :
    ν ∈ detects x (Real.sqrt s) ↔ focus s k x ν ∈ detects 0 1 := by
  obtain ⟨c,pc,d⟩ := focusProfile cf e hs k x
  let g (z) := c*f (z*Real.sqrt s + x)
  have cg : Continuous g := by unfold g; fun_prop
  rw [detectsSpec cf e,detectsSpec cg d]
  simp only [NNReal.coe_eq_zero]
  rw [intervalCrossing (isClosed_eq cf continuous_const),
    intervalCrossing (isClosed_eq cg continuous_const)]
  simp only [mem_ofPred_eq,g,mul_eq_zero,pc.ne',false_or]
  exact and_congr (affineVisits (Real.sqrt_pos.mpr hs) x (fun z => f z = 0))
    (affineVisits (Real.sqrt_pos.mpr hs) x (fun z => f z ≠ 0))

noncomputable def zoomKernel (K : ℝ≥0 → Kernel FM FM) (k : ℝ) : Prop :=
  ∀ s t x : ℝ, 0 < s → 0 ≤ t → t ≤ s → ∀ μ : FM,
    (K t.toNNReal μ).map (focus s k x) = K (t/s).toNNReal (focus s k x μ)

noncomputable def unitHit (K : ℝ≥0 → Kernel FM FM) (μ : FM) :=
  ∫ ν, hitRead 0 1 ν ∂K 1 μ

theorem unitHitMeas (K : ℝ≥0 → Kernel FM FM) : Measurable (unitHit K) :=
  (hitReadMeas 0 1).stronglyMeasurable.integral_kernel.measurable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {K : ℝ≥0 → Kernel FM FM}
    {v : Ω → ℝ → ℝ≥0}

theorem hitFromState (ad : Adapted F X) (ht : 0 < T)
    (left : ∀ᵐ w ∂P, Tendsto (fun s => X s w) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal w)))
    (tr : ∀ d, Shift.Transition P F X d (K d)) (z : zoomKernel K k)
    (cv : ∀ w, Continuous (v w))
    (eq : ∀ᵐ w ∂P, (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure (v w)) :
    hitLaw P F (unitHit K) X k ht (fun w => frontier {y | (v w y : ℝ) = 0}) := by
  classical
  refine ⟨fun x r _ => preterminalHitRead ad ht left cv eq x r,?_⟩
  intro s x hs le
  let f := hitRead 0 1 ∘ focus s k x
  have mf : Measurable f := (hitReadMeas _ _).comp (focusMeas _ _ _)
  have ev : (ballHit (fun w => frontier {y | (v w y : ℝ) = 0}) x (Real.sqrt s)).indicator
      (fun _ => (1:ℝ)) =ᵐ[P] fun w => f (X T.toNNReal w) := by
    refine (hitReadEq cv eq x (Real.sqrt s)).trans ?_
    filter_upwards [eq] with w hw
    exact if_congr (hitFocus (cv w) hw hs k x) rfl rfl
  have i : Integrable (fun w => f (X T.toNNReal w)) P :=
    (integrable_const (1:ℝ)).indicator
      (((focusMeas s k x).comp (ad.measurable (i:=T.toNNReal))) (detectsMeas 0 1))
  have cp := futureProjection ad (sub_nonneg.mpr le) hs.le (tr _) mf
    (by rw [sub_add_cancel]; exact i)
  rw [sub_add_cancel] at cp
  refine (condExp_congr_ae ev).trans (cp.trans ?_)
  filter_upwards with w
  have e := z s s x hs hs.le le_rfl (X (T-s).toNNReal w)
  rw [div_self hs.ne',Real.toNNReal_one] at e
  change (∫ ν, hitRead 0 1 (focus s k x ν) ∂K s.toNNReal (X (T-s).toNNReal w)) =
    ∫ ν, hitRead 0 1 ν ∂K 1 (focus s k x (X (T-s).toNNReal w))
  rw [← e,integral_map (focusMeas s k x).aemeasurable
    (hitReadMeas 0 1).aestronglyMeasurable]

end CriticalGeometry
