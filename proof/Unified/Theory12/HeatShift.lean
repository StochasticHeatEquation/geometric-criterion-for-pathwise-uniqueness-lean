import Unified.Theory12.SquareMass

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

def laterImpulse (δ T s y : ℝ) (p : ℝ × ℝ) :=
  if s < p.1 then freeImpulse T s y (p + (δ,0)) else 0

theorem free_value (T s y : ℝ) (p : ℝ × ℝ) :
    freeImpulse T s y p =
      if p.1-s ∈ Set.Ioo 0 T then heatKernel (p.1-s) (p.2-y) else 0 := by
  simp [freeImpulse,Set.indicator,slab,sub_eq_add_neg]

theorem later_value (δ T s y : ℝ) (p : ℝ × ℝ) :
    laterImpulse δ T s y p =
      if s < p.1 then
        if p.1+δ-s ∈ Set.Ioo 0 T then heatKernel (p.1+δ-s) (p.2-y) else 0
      else 0 := by
  simp [laterImpulse,free_value]

theorem later_limit {δ : ℕ → ℝ} (hd : ∀ n, 0 < δ n) (hl : Tendsto δ atTop (𝓝 0))
    (T s y : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun n => laterImpulse (δ n) T s y p) atTop (𝓝 (freeImpulse T s y p)) := by
  simp_rw [later_value,free_value]
  by_cases hs : s < p.1
  · simp only [ite_eq_left hs]
    have hp := sub_pos.mpr hs
    have ht := (hl.const_add p.1).sub_const s
    rw [add_zero] at ht
    by_cases he : p.1-s < T
    · have hh : p.1-s ∈ Set.Ioo 0 T := ⟨hp,he⟩
      rw [ite_eq_left hh]
      have hc : ContinuousAt (fun t : ℝ =>
          (Real.sqrt (2*Real.pi*t))⁻¹ * Real.exp (-((p.2-y)^2)/(2*t))) (p.1-s) := by
        fun_prop (disch := positivity)
      rw [heatKernel,ite_eq_left hp]
      refine (hc.tendsto.comp ht).congr' ?_
      filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hh)] with n hn
      simp [hn,heatKernel]
    · have h1 (n : ℕ) : p.1+δ n-s ∉ Set.Ioo 0 T := fun h => by linarith [h.2,hd n]
      simp only [ite_eq_right (show p.1-s ∉ Set.Ioo 0 T from fun h => he h.2)]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [ite_eq_right (h1 n)]
  · have h0 : p.1-s ∉ Set.Ioo 0 T := fun h => hs (sub_pos.mp h.1)
    simp [hs,h0]

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {T : ℝ} {s y b : α → ℝ}

set_option maxHeartbeats 400000 in
theorem later_square (hT : 0 < T) (hs : Measurable s) (hy : Measurable y)
    (hb : Measurable b) (hi : MemLp b 2 ν) (δ : ℝ) :
    MemLp (fun p : α × ℝ × ℝ => laterImpulse δ T (s p.1) (y p.1) p.2 * b p.1)
      2 (ν.prod volume) ∧
    (∫ p : α × ℝ × ℝ, (laterImpulse δ T (s p.1) (y p.1) p.2 * b p.1)^2 ∂ν.prod volume) ≤
      ∫ p : α × ℝ × ℝ, (freeImpulse T (s p.1) (y p.1) p.2 * b p.1)^2 ∂ν.prod volume := by
  let f (p : α × ℝ × ℝ) := freeImpulse T (s p.1) (y p.1) p.2 * b p.1
  let g (p : α × ℝ × ℝ) := f (p.1,p.2 + (δ,0))
  let S := {p : α × ℝ × ℝ | s p.1 < p.2.1}
  have hm : MeasurableSet S := measurableSet_lt (hs.comp measurable_fst) measurable_snd.fst
  have hh : MeasurePreserving (fun p : α × ℝ × ℝ => (p.1,p.2 + (δ,0)))
      (ν.prod volume) (ν.prod volume) :=
    (MeasurePreserving.id ν).skew_product (g := fun _ p => p + (δ,0))
      (measurable_snd.add measurable_const)
      (ae_of_all _ fun _ => (measurePreserving_add_right volume (δ,(0:ℝ))).map_eq)
  obtain ⟨hf,ha⟩ := free_rows hT hs hy hb hi
  have hk : MemLp g 2 (ν.prod volume) :=
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ha).comp_measurePreserving hh
  have he : (fun p : α × ℝ × ℝ => laterImpulse δ T (s p.1) (y p.1) p.2 * b p.1) =
      S.indicator g := by
    ext p
    simp [laterImpulse,S,Set.indicator,g,f,ite_mul]
  simp_rw [show ∀ p : α × ℝ × ℝ, laterImpulse δ T (s p.1) (y p.1) p.2 * b p.1 =
    S.indicator g p from fun p => congrFun he p]
  refine ⟨hk.indicator hm.nullMeasurableSet, (integral_mono (hk.indicator hm.nullMeasurableSet).integrable_sq
    hk.integrable_sq ?_).trans_eq ?_⟩
  · intro p
    simp only [Set.indicator]
    split <;> simp [sq_nonneg]
  · rw [integral_prod _ hk.integrable_sq,integral_prod _ ha]
    exact integral_congr_ae (ae_of_all _ fun z =>
      integral_add_right_eq_self (fun p => f (z,p)^2) (δ,(0:ℝ)))

theorem later_nonneg (δ T s y : ℝ) (p : ℝ × ℝ) :
    0 ≤ laterImpulse δ T s y p ∧ 0 ≤ freeImpulse T s y p := by
  rw [later_value,free_value]
  exact ⟨ite_nonneg (ite_nonneg (heatKernel_nonneg _ _) le_rfl) le_rfl,
    ite_nonneg (heatKernel_nonneg _ _) le_rfl⟩

theorem square_sections {f : α × ℝ × ℝ → ℝ} {F : ℕ → α × ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (ν.prod volume)) (hF : ∀ n, MemLp (F n) 2 (ν.prod volume))
    (hx : Tendsto (fun n => ∫ p, (F n p - f p)^2 ∂ν.prod volume) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ p : ℝ × ℝ ∂volume,
      Tendsto (fun n => ∫ z, (F (r n) (z,p) - f (z,p))^2 ∂ν) atTop (𝓝 0) := by
  let D (n : ℕ) (p : ℝ × ℝ) := ∫ z, (F n (z,p) - f (z,p))^2 ∂ν
  have hD (n) : Integrable (D n) := ((hF n).sub hf).integrable_sq.integral_prod_right
  refine nonnegative_subseq hD (fun _ _ => integral_nonneg fun _ => sq_nonneg _) ?_
  exact hx.congr' (Eventually.of_forall fun n => integral_prod_symm _ ((hF n).sub hf).integrable_sq)

end Unified.Theory12
