import Unified.ResolveSemigroup

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
namespace ZoomTime

/-- Choose the first duration before seeing the upper bound for the
last one. The middle time is in the units of the transition kernel. -/
theorem choose {b δ₀ : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1/16)) (h₀ : 0 < δ₀) :
    ∃ s ∈ Ioo (0 : ℝ) δ₀, ∀ δ₁ : ℝ, 0 < δ₁ →
      ∃ u ∈ Ioo (0 : ℝ) δ₁, ∃ t : ℝ≥0,
        (t : ℝ) = 1-b-s-u ∧ (t : ℝ) ∈ Icc (1/2 : ℝ) 1 ∧
        s + (t : ℝ) + u = 1-b ∧ s.toNNReal + t + u.toNNReal = (1-b).toNNReal := by
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min h₀ (by norm_num : (0 : ℝ) < 1/8))
  obtain ⟨hs₀,hs₁⟩ := lt_min_iff.mp hs'
  refine ⟨s,⟨hs,hs₀⟩,fun δ₁ h₁ => ?_⟩
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min h₁ (by norm_num : (0 : ℝ) < 1/8))
  obtain ⟨hu₀,hu₁⟩ := lt_min_iff.mp hu'
  obtain ⟨hb₀,hb₁⟩ := hb
  have ht : 0 ≤ 1-b-s-u := by linarith
  refine ⟨u,⟨hu,hu₀⟩,(1-b-s-u).toNNReal,Real.coe_toNNReal _ ht,?_,?_,?_⟩
  · rw [Real.coe_toNNReal _ ht]
    exact ⟨by linarith,by linarith⟩
  · rw [Real.coe_toNNReal _ ht]
    ring
  apply NNReal.eq
  rw [NNReal.coe_add,NNReal.coe_add,Real.coe_toNNReal _ hs.le,Real.coe_toNNReal _ ht,
    Real.coe_toNNReal _ hu.le,Real.coe_toNNReal _ (show 0 ≤ 1-b by linarith)]
  ring

variable {X : Type*} [MeasurableSpace X] {K : ℝ≥0 → Kernel X X}
    {x : X} {E O : Set X} {r u T : ℝ≥0}

/-- Integrate the last-stage lower bound over the qualifying states.
Only one row of the Chapman–Kolmogorov equation is used. -/
theorem bind_ennreal (ck : K (r+u) x = (K r x).bind (K u)) (ht : r+u = T)
    (hE : MeasurableSet E) (hO : MeasurableSet O)
    {p q : ℝ≥0∞} (hp : p ≤ K r x E) (hq : ∀ y ∈ E, q ≤ K u y O) :
    p*q ≤ K T x O := by
  rw [← ht,ck,Measure.bind_apply hO (K u).measurable.aemeasurable,mul_comm]
  refine (mul_le_mul_right hp q).trans ?_
  rw [← setLIntegral_const,← lintegral_indicator hE]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    exact hq y hy
  rw [indicator_of_notMem hy]
  exact zero_le

variable [∀ v, IsMarkovKernel (K v)]

theorem bind_real (ck : K (r+u) x = (K r x).bind (K u)) (ht : r+u = T)
    (hE : MeasurableSet E) (hO : MeasurableSet O)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h₁ : p ≤ (K r x).real E)
    (h₂ : ∀ y ∈ E, q ≤ (K u y).real O) :
    p*q ≤ (K T x).real O ∧ ENNReal.ofReal (p*q) ≤ K T x O := by
  have h : ENNReal.ofReal (p*q) ≤ K T x O := by
    rw [ENNReal.ofReal_mul' hq]
    exact bind_ennreal ck ht hE hO
      ((ENNReal.ofReal_le_ofReal h₁).trans ENNReal.ofReal_toReal_le)
      (fun y hy => (ENNReal.ofReal_le_ofReal (h₂ y hy)).trans ENNReal.ofReal_toReal_le)
  have hr := ENNReal.toReal_mono (measure_ne_top (K T x) O) h
  rw [ENNReal.toReal_ofReal (mul_nonneg hp hq)] at hr
  exact ⟨hr,h⟩

end ZoomTime

variable {X ι : Type*} [MeasurableSpace X] {K : ℝ≥0 → Kernel X X}
    [∀ v, IsMarkovKernel (K v)] {box : Set ι} {start : ι → X} {b δ₀ : ℝ}

/-- The same schedule works throughout the box. Bounds are quantified
after all durations have been chosen. The map start allows a box of
nonzero states and a kernel on all finite measures. -/
theorem zoom_three_time_bind (hb : b ∈ Ioo (0 : ℝ) (1/16)) (h₀ : 0 < δ₀)
    (ck : ∀ i ∈ box, ∀ r u, K (r+u) (start i) = (K r (start i)).bind (K u)) :
    ∃ s ∈ Ioo (0 : ℝ) δ₀, ∀ δ₁ : ℝ, 0 < δ₁ →
      ∃ u ∈ Ioo (0 : ℝ) δ₁, ∃ t : ℝ≥0,
        (t : ℝ) = 1-b-s-u ∧ (t : ℝ) ∈ Icc (1/2 : ℝ) 1 ∧
        s + (t : ℝ) + u = 1-b ∧ s.toNNReal + t + u.toNNReal = (1-b).toNNReal ∧
        ∀ E O : Set X, MeasurableSet E → MeasurableSet O →
        ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        (∀ i ∈ box, p ≤ (K (s.toNNReal+t) (start i)).real E) →
        (∀ y ∈ E, q ≤ (K u.toNNReal y).real O) →
        ∀ i ∈ box, p*q ≤ (K (1-b).toNNReal (start i)).real O ∧
          ENNReal.ofReal (p*q) ≤ K (1-b).toNNReal (start i) O := by
  obtain ⟨s,hs,nextTime⟩ := ZoomTime.choose hb h₀
  refine ⟨s,hs,fun δ₁ h₁ => ?_⟩
  obtain ⟨u,hu,t,ht,hr,he,hn⟩ := nextTime δ₁ h₁
  refine ⟨u,hu,t,ht,hr,he,hn,?_⟩
  intro E O hE hO p q hp hq first last i hi
  exact ZoomTime.bind_real (ck i hi _ _) hn hE hO hp hq (first i hi) last

/-- The last cutoff may depend on the first duration and the qualifying
set. Even the first probability can be chosen after the free time. -/
theorem ZoomTime.positive (hb : b ∈ Ioo (0 : ℝ) (1/16)) (h₀ : 0 < δ₀)
    (ck : ∀ i ∈ box, ∀ r u, K (r+u) (start i) = (K r (start i)).bind (K u))
    {O : Set X} (hO : MeasurableSet O)
    (steps : ∀ s ∈ Ioo (0 : ℝ) δ₀, ∃ E : Set X, MeasurableSet E ∧
      (∀ t : ℝ≥0, (t : ℝ) ∈ Icc (1/2 : ℝ) 1 →
        ∃ p : ℝ, 0 < p ∧ ∀ i ∈ box, p ≤ (K (s.toNNReal+t) (start i)).real E) ∧
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ u ∈ Ioo (0 : ℝ) δ₁,
        ∃ q : ℝ, 0 < q ∧ ∀ y ∈ E, q ≤ (K u.toNNReal y).real O) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ∈ box, ENNReal.ofReal c ≤ K (1-b).toNNReal (start i) O := by
  obtain ⟨s,hs,nextTime⟩ := zoom_three_time_bind hb h₀ ck
  obtain ⟨E,hE,first,δ₁,h₁,last⟩ := steps s hs
  obtain ⟨u,hu,t,_,hr,_,_,combine⟩ := nextTime δ₁ h₁
  obtain ⟨p,hp,hf⟩ := first t hr
  obtain ⟨q,hq,hl⟩ := last u hu
  exact ⟨p*q,mul_pos hp hq,fun i hi => (combine E O hE hO p q hp.le hq.le hf hl i hi).2⟩

open Unified.Shift Unified.Stable SheTheorem
universe v

/-- Convert the joint success event from the stable first and free
segments to a marginal bound and the required semigroup row. -/
theorem ZoomTime.stable_row {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {γ : ℝ} {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
    {Y : Paths.Process Ω} {w : Paths.Field Ω} (h : Unified.Stable.Solution D γ μ Y w)
    {s : ℝ} {t : ℝ≥0} {A E : Set (FiniteMeasure ℝ)} (hE : MeasurableSet E)
    {p : ℝ} (hp : p ≤ P.real {ω | Y s.toNNReal ω ∈ A ∧ Y (s.toNNReal+t) ω ∈ E}) :
    let J := jumpKernel.{v} (b := a) h.toLocal.admissible
    p ≤ (J (s.toNNReal+t) μ).real E ∧ ∀ r u, J (r+u) μ = (J r μ).bind (J u) := by
  have hj := (jump_start_iff.mp h.toLocal).2
  refine ⟨?_,jump_chapman hj⟩
  have hm : Measurable (Y (s.toNNReal+t)) := (h.paths.adapted _).mono (F.le _) le_rfl
  rw [← jump_from_state hj,measureReal_def,Measure.map_apply hm hE]
  exact hp.trans (measureReal_mono fun _ hω => hω.2)

end Unified.Theory10
