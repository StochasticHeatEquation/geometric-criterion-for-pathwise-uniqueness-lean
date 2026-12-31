import Unified.Theory11.Exit

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {r : Ω → ℝ≥0} {I : ℝ≥0 → Ω → ℝ} {Y : Ω → Path D}

lemma section_gap (h : Regular F a X) (k : ℕ) (P : Model D) (i : ↥D) (M : ℝ)
    (hst : s ≤ t) :
    let σ := fun ω => (exitTime X T k ω : WithTop ℝ≥0)
    let f := stopped σ (field P 0 T 0 M i X)
    stopped σ (field P s t 0 M i (sectionPath a X T k)) =
      stopped (fun _ => (t : WithTop ℝ≥0)) f - stopped (fun _ => (s : WithTop ℝ≥0)) f := by
  intro σ f
  funext p
  by_cases hp : p ∈ untilSet σ
  · have hz : 0 < p.2.1 := hp.1
    have hr : p.2.1 ≤ exitTime X T k p.1 := WithTop.coe_le_coe.mp hp.2
    have ha : ‖a p.1‖ ≤ k := by
      by_contra hn
      rw [exit_zero h hn] at hr
      exact hz.not_ge hr
    have he : pre (sectionPath a X T k p.1) p.2.1 = pre (X p.1) p.2.1 := by
      rw [sectionPath,ite_eq_left ha]
      exact halt_pre (τ := σ) (h.paths p.1) hz hp.2
    have hu (u : ℝ≥0) : p ∈ untilSet (fun _ => (u : WithTop ℝ≥0)) ↔ p.2.1 ≤ u :=
      ⟨fun h => WithTop.coe_le_coe.mp h.2,fun hh => ⟨hz,WithTop.coe_le_coe.mpr hh⟩⟩
    have hv := hr.trans (exit_le _ _ _ _)
    simp only [Pi.sub_apply,stopped,indicator_of_mem hp]
    rcases lt_or_ge s p.2.1 with hq|hq
    · rw [indicator_of_notMem (mt (hu s).mp hq.not_ge)]
      by_cases hb : p.2.1 ≤ t
      · rw [indicator_of_mem ((hu t).mpr hb)]
        simp [f,stopped,hp,field,noise,he,hz,hq,hv,hb]
      · rw [indicator_of_notMem (mt (hu t).mp hb)]
        simp [field,noise,hb]
    · rw [indicator_of_mem ((hu t).mpr (hq.trans hst)),indicator_of_mem ((hu s).mpr hq)]
      simp [field,noise,hq.not_gt]
  · simp [f,stopped,hp,indicator]

lemma section_velocity (h : Regular F a X) (k : ℕ) (P : Model D) (i : ↥D) (c : ℝ)
    (T : ℝ≥0) (ω : Ω) :
    let r := exitTime X T k
    let V := sectionPath a X T k ω
    let f := velocity P c V (r ω) i
    IntegrableOn f (Ioc 0 T) clock ∧ ∀ u : ℝ≥0,
      V u i - V 0 i - (∫ v in Ioc 0 u, f v ∂clock) =
      X ω (min (r ω) u) i - a ω i -
        ∫ v in Ioc 0 (min (r ω) u), drift P c (X ω v) i ∂clock := by
  intro r V f
  let σ := fun w => (r w : WithTop ℝ≥0)
  by_cases ha : ‖a ω‖ ≤ k
  · have he : f = velocity P c (haltPath X σ ω) (σ ω) i := by
      unfold f V
      rw [sectionPath,ite_eq_left ha]
      rfl
    rw [he]
    constructor
    · rw [velocity_halt]
      exact (drift_int P c T i (h.paths ω)).indicator (allowed_meas _)
    · intro u
      rw [velocity_read]
      have hd : cut (σ ω) u = min (r ω) u := rfl
      rw [hd]
      simp [V,sectionPath,ha,h.starts,r]
  · have hr : r ω = 0 := exit_zero h ha T
    have he : f = 0 := by
      funext v
      unfold f velocity
      split
      · simp [V,sectionPath,ha,drift,heat,ext0,P.zero]
      · rfl
    rw [he]
    simp [V,sectionPath,ha,hr,h.starts]
    exact integrable_zero _ _ _


theorem stopped_layer [F.IsComplete μ] [F.IsRightContinuous]
    (h : OnWindow P N T M a X) (hM : 0 < M) (k : ℕ) :
    Layer P N 0 M T (fun ω => (exitTime X T k ω : WithTop ℝ≥0)) (sectionPath a X T k) := by
  let r := exitTime X T k
  have hr := exit_stop h.reg T k
  have ha := section_regular h.reg T k
  obtain ⟨S,hS⟩ := exit_envelope h hM k
  refine ⟨hr,ae_of_all _ ha.paths,?_⟩
  intro s t hst ht i
  obtain ⟨I,hi,hc,he⟩ := h.eqn i
  have hf := exit_square h hM k i
  have hv := freeze_again hi (field_at_zero _ _ _ _ _) hr hf
  have hp := adapted_pred ha.adapted ha.paths P 0 M s t i
  let B := fun (t u : ℝ≥0) ω => I (min (r ω) (min u t)) ω
  refine ⟨hp,cap_mem hM hst ht i ha.paths hp.measurable hS,fun u => B t u - B s u,?_,?_,?_⟩
  · filter_upwards with ω
    have hb (w : ℝ≥0) : IsCadlag (fun u => B w u ω) := by
      simp only [B,min_comm (b := w)]
      exact Unified.Tail.cadlag_min (Unified.Tail.cadlag_min (hc ω) (r ω)) w
    exact (hb t).sub (hb s)
  · intro u
    exact ((hv t u).sub (hv s u)).trans
      (process_diff _ _ _ _ _ _ (section_gap h.reg k P i M hst) u)
  · filter_upwards [he] with ω hw u hu
    obtain ⟨hV,hb⟩ := section_velocity h.reg k P i (compensation α M) T ω
    refine ⟨hV.mono_set (Ioc_subset_Ioc bot_le (hu.2.trans ht)),?_⟩
    have hd := integral_diff hV hu.1 (hu.2.trans ht)
    simp only [Pi.sub_apply,B,min_eq_left hu.2,min_eq_right hu.1]
    rw [hw _ ((min_le_right _ _).trans (hu.2.trans ht)),
      hw _ ((min_le_right _ _).trans (hst.trans ht)),← hb u,← hb s]
    linarith

theorem window_cover [F.IsComplete μ] [F.IsRightContinuous]
    (h : OnWindow P N T M a X) (hM : 0 < M) :
    ∃ (σ : ℕ → Ω → WithTop ℝ≥0) (W : ℕ → Ω → Path D),
      (∀ k, Layer P N 0 M T (σ k) (W k)) ∧ (∀ k ω, localStart a k ω = W k ω 0) ∧
      ∀ ω, ∃ k : ℕ, ‖a ω‖ ≤ k ∧ (T : WithTop ℝ≥0) ≤ σ k ω ∧
        EqOn (X ω) (W k ω) (Iic T) := by
  refine ⟨fun k ω => ↑(exitTime X T k ω),sectionPath a X T,stopped_layer h hM,
    fun k ω => ((section_regular h.reg T k).starts ω).symm,?_⟩
  intro ω
  obtain ⟨k,hk,he⟩ := exit_cover h.reg ω T
  refine ⟨k,hk,WithTop.coe_le_coe.mpr he.ge,?_⟩
  intro u hu
  simp only [sectionPath,hk,ite_true,he,min_eq_right (mem_Iic.mp hu)]


end Unified.Theory11
