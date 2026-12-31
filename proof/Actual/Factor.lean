import Actual.Augment
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory TopologicalSpace PathSpace

theorem pass_factor {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    {E U V : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [MetrizableSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Z : ∀ n, Ωn n → E} {X : Ω → E} {f : E → U} {g : E → V}
    (hf : Continuous f) (hg : Continuous g) (h : TendstoInDistribution Z atTop X Pn P)
    (hi : ∀ n, IndepFun (f ∘ Z n) (g ∘ Z n) (Pn n)) : IndepFun (f ∘ X) (g ∘ X) P := by
  have hf' := h.continuous_comp hf
  have hg' := h.continuous_comp hg
  have hfg := h.continuous_comp (hf.prodMk hg)
  have hc := ProbabilityMeasure.continuous_prod.tendsto _ |>.comp
    (hf'.tendsto.prodMk_nhds hg'.tendsto)
  have he := tendsto_nhds_unique_of_eventuallyEq hfg.tendsto hc
    (Eventually.of_forall fun n => ProbabilityMeasure.toMeasure_injective
      ((hi n).map_prod_eq_prod_map_map (hf'.forall_aemeasurable n) (hg'.forall_aemeasurable n)))
  exact (indepFun_iff_map_prod_eq_prod_map_map hf'.aemeasurable_limit hg'.aemeasurable_limit).mpr
    (congrArg ProbabilityMeasure.toMeasure he)

abbrev Obs := ℕ × Node
abbrev SeqR := Obs → ℝ
def pastField (t : ℝ≥0) (e : Space) : SeqR := fun p =>
  if 2 ≤ p.2.1 ∧ start p.1 p.2 ≤ t then observe p.1 p.2 e else 0
def pastRaw (t : ℝ≥0) (A : ArrayR) : SeqR := fun p =>
  if 2 ≤ p.2.1 ∧ stop p.1 p.2 ≤ t then A (address p.1 p.2) else 0
def laterRaw (t : ℝ≥0) (A : ArrayR) : SeqR := fun p =>
  if 2 ≤ p.2.1 ∧ t ≤ start p.1 p.2 then A (address p.1 p.2) else 0
def before (t : ℝ≥0) (z : State) := (pastField t z.1,pastRaw t z.2)
def afterCut (t : ℝ≥0) (z : State) := laterRaw t z.2

theorem pastField_cont (t : ℝ≥0) : Continuous (pastField t) := by
  apply continuous_pi
  rintro ⟨i,c⟩
  by_cases hz : 2 ≤ c.1 ∧ start i c ≤ t
  · simp only [pastField,ite_eq_left hz]
    exact observe_cont hz.1 i
  simp only [pastField,ite_eq_right hz]
  exact continuous_const

theorem before_cont (t : ℝ≥0) : Continuous (before t) := by
  apply ((pastField_cont t).comp continuous_fst).prodMk
  apply continuous_pi
  rintro ⟨i,c⟩
  by_cases hz : 2 ≤ c.1 ∧ stop i c ≤ t
  · simp only [pastRaw,ite_eq_left hz]
    exact (continuous_apply (address i c)).comp continuous_snd
  simp only [pastRaw,ite_eq_right hz]
  exact continuous_const

theorem after_cont (t : ℝ≥0) : Continuous (afterCut t) := by
  apply continuous_pi
  rintro ⟨i,c⟩
  by_cases hz : 2 ≤ c.1 ∧ t ≤ start i c
  · simp only [afterCut,laterRaw,ite_eq_left hz]
    exact (continuous_apply (address i c)).comp continuous_snd
  simp only [afterCut,laterRaw,ite_eq_right hz]
  exact continuous_const

omit m in
theorem field_le (Z : Ω → Space) (t : ℝ≥0) :
    seen Z t ≤ MeasurableSpace.comap (pastField t ∘ Z) inferInstance := by
  refine iSup_le fun i => iSup_le fun c => iSup_le fun hf => iSup_le fun ht => ?_
  have he : observe i c ∘ Z = (fun s : SeqR => s (i,c)) ∘ (pastField t ∘ Z) := by
    funext ω
    simp [pastField,hf,ht]
  rw [he]
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono ((measurable_pi_apply (X:=fun _ : Obs => ℝ) (i,c)).comap_le)

open Driven PathSpace
variable [IsProbabilityMeasure P] [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)
local notation "uₖ" => stage D L μ b hk h.range

theorem past_meas (t : ℝ≥0) :
    Measurable[F t] (before t ∘ pairAt D L μ b hk h.range) := by
  apply Measurable.prodMk
  · apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (F t) _
    rintro ⟨i,c⟩
    by_cases hz : 2 ≤ c.1 ∧ start i c ≤ t
    · simp only [pairAt,pastField,ite_eq_left hz]
      exact (field_known (stage_pred D L μ b hk h.range) (stage_rep D L μ b hk h.range)
        hz.1 i).mono (F.mono hz.2) le_rfl
    simp only [pairAt,pastField,ite_eq_right hz]
    exact measurable_const
  · apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (F t) _
    rintro ⟨i,c⟩
    by_cases hz : 2 ≤ c.1 ∧ stop i c ≤ t
    · simp only [pairAt,pastRaw,ite_eq_left hz,Limit.raw,coordinate_at _ _ hz.1]
      change Measurable[F t] (trace (fun ω => Limit.select L (D.N ω)) (Limit.select L (intensity δ)) i c)
      rw [← cell_value D L hz.1 (le_refl (stop i c))]
      exact (D.value_adapted (cell_window L hz.1 i) _).mono (F.mono hz.2) le_rfl
    simp only [pairAt,pastRaw,ite_eq_right hz]
    exact measurable_const

theorem pre_factor (t : ℝ≥0) :
    IndepFun (before t ∘ pairAt D L μ b hk h.range) (afterCut t ∘ pairAt D L μ b hk h.range) P := by
  have hf : Measurable[aug P (futureCounts D.count t)] (afterCut t ∘ pairAt D L μ b hk h.range) := by
    apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (aug P (futureCounts D.count t)) _
    rintro ⟨i,c⟩
    by_cases hz : 2 ≤ c.1 ∧ t ≤ start i c
    · simp only [Function.comp,afterCut,pairAt,laterRaw,ite_eq_left hz]
      exact future_cell D L i hz.1 hz.2
    simp only [Function.comp,afterCut,pairAt,laterRaw,ite_eq_right hz]
    exact measurable_const
  exact indep_of_indep_of_le (aug_indep (D.future t))
    ((past_meas D L μ b hk h t).comap_le.trans (le_aug P (F t))) hf.comap_le

end SHEClosed.Actual.Tight
