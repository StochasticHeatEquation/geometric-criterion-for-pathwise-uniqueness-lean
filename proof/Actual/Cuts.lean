import Actual.PastStrip
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace

@[instance_reducible] def now (Z : Ω → State) (t : ℝ≥0) :=
  MeasurableSpace.comap (before t ∘ Z) inferInstance

@[instance_reducible] def later (Z : Ω → State) (t : ℝ≥0) :=
  MeasurableSpace.comap (afterCut t ∘ Z) inferInstance

def Factors (P : Measure Ω) (Z : Ω → State) :=
  ∀ t, Indep (now Z t) (later Z t) P

variable {Z : Ω → State} {s t : ℝ≥0}

omit m in
theorem now_mono (Z : Ω → State) : Monotone (now Z) := by
  intro s t hst
  have hm : Measurable[now Z t] (before t ∘ Z) := Measurable.of_comap_le le_rfl
  let : MeasurableSpace Ω := now Z t
  apply Measurable.comap_le (f:=before s ∘ Z)
  apply Measurable.prodMk
  · apply Measurable.of_eval
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ start i c ≤ s
    · have ht := And.intro h.1 (h.2.trans hst)
      simpa only [Function.comp_def,before,pastField,ite_eq_left h,ite_eq_left ht] using
        (measurable_pi_apply (i,c)).comp hm.fst
    simp only [pastField,ite_eq_right h]
    exact measurable_const
  · apply Measurable.of_eval
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ stop i c ≤ s
    · have ht := And.intro h.1 (h.2.trans hst)
      simpa only [Function.comp_def,before,pastRaw,ite_eq_left h,ite_eq_left ht] using
        (measurable_pi_apply (i,c)).comp hm.snd
    simp only [pastRaw,ite_eq_right h]
    exact measurable_const

omit m in
theorem later_anti (Z : Ω → State) : Antitone (later Z) := by
  intro s t hst
  have hm : Measurable[later Z s] (afterCut s ∘ Z) := Measurable.of_comap_le le_rfl
  let : MeasurableSpace Ω := later Z s
  apply Measurable.comap_le (f:=afterCut t ∘ Z)
  apply Measurable.of_eval
  rintro ⟨i,c⟩
  by_cases h : 2 ≤ c.1 ∧ t ≤ start i c
  · have hs := And.intro h.1 (hst.trans h.2)
    simpa only [Function.comp_def,afterCut,laterRaw,ite_eq_left h,ite_eq_left hs] using
      (measurable_pi_apply (i,c)).comp hm
  simp only [Function.comp_def,afterCut,laterRaw,ite_eq_right h]
  exact measurable_const

omit m in
theorem seen_now (Z : Ω → State) (t : ℝ≥0) : seen (Prod.fst ∘ Z) t ≤ now Z t := by
  have hm : Measurable[now Z t] (before t ∘ Z) := Measurable.of_comap_le le_rfl
  exact (field_le _ _).trans hm.fst.comap_le

def current (hz : Measurable Z) : Filtration ℝ≥0 m where
  seq := now Z
  mono' := now_mono Z
  le' t := ((before_cont t).measurable.comp hz).comap_le

theorem now_kept (hz : Measurable Z) (t : ℝ≥0) :
    Measurable[now Z t] (fun ω => kept t (Z ω).1) :=
  kept_meas (F:=current hz) hz.fst (seen_now Z) t

theorem full_factor (hz : Measurable Z) (hi : Factors P Z) (t : ℝ≥0) :
    Indep (aug P (MeasurableSpace.comap
      (fun ω => (kept t (Z ω).1,pastRaw t (Z ω).2)) inferInstance)) (aug P (later Z t)) P := by
  have hm : Measurable[now Z t] (before t ∘ Z) := Measurable.of_comap_le le_rfl
  exact indep_of_indep_of_le (aug_indep (hi t))
    (aug_mono ((now_kept hz t).prodMk hm.snd).comap_le) le_rfl

open Driven PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Vn" => (fun n => stage (D n) (L n) μ b (hp n) h.range)

omit [∀ n, (Fn n).IsRightContinuous] in
theorem factor_limit [IsProbabilityMeasure P] (law : TendstoInDistribution
    (fun n => pairAt (D n) (L n) μ b (hp n) h.range) atTop Z Pn P) :
    Factors P Z :=
  fun t => pass_factor (before_cont t) (after_cont t) law
    (fun n => pre_factor (D n) (L n) μ b (hp n) h t)

theorem joint_cut (hj : ∀ n, 2 ≤ j n) (hc : C ≠ ∞) (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    ∃ (ν : ProbabilityMeasure State) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoInDistribution (fun n => pairAt (D (φ n)) (L (φ n)) μ b (hp (φ n)) h.range)
        atTop id (fun n => Pn (φ n)) (ν : Measure State) ∧ Factors (ν : Measure State) id := by
  obtain ⟨ν,φ,hφ,law⟩ := joint_limit D L μ b hp h hj hc hs
  exact ⟨ν,φ,hφ,law,factor_limit (fun n => D (φ n)) (fun n => L (φ n))
    μ b (fun n => hp (φ n)) h law⟩

end SHEClosed.Actual.Tight
