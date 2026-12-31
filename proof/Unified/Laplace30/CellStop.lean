import Unified.Laplace30.MarkHorizon
import Unified.Laplace30.ReadClip
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} {η : ℝ}
    {X Y B G : ℝ × Ω × ℝ → ℝ} {hK : 0 < K}
    {J : ℝ → Ω → Prop}

variable {τ : Ω → WithTop ℝ≥0}

theorem plane_clip_meas (hτ : IsStoppingTime F τ) (hx : Measurable X) :
    Measurable (clip τ X) := by
  have hm : Measurable (fun z : ℝ × Ω × ℝ => (z.1.toNNReal,z.2.1)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd.fst
  exact Measurable.ite (hm (predictable_le_ambient F _ (predictable_stochasticInterval hτ)))
    hx measurable_const

omit [IsProbabilityMeasure P] in
theorem plane_clip_mem (hτ : IsStoppingTime F τ) (hx : Measurable X)
    (hi : MemLp X 2 (planeNoise P)) : MemLp (clip τ X) 2 (planeNoise P) := by
  refine hi.mono (plane_clip_meas hτ hx).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  unfold clip
  split <;> simp

omit m in
theorem bind_clip (τ : Ω → WithTop ℝ≥0) (k : ℝ → ℝ → ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (q : ℝ × Ω × ℝ → ℝ) :
    bindRow k p (emit A ξ γ q (clip τ X)) =
      stopField τ (bindRow k p (emit A ξ γ q X)) := by
  funext s ω y
  simp only [bindRow,emit,clip,stopField,Real.toNNReal_coe]
  split_ifs
  · rfl
  · simp [Couple.shifted,indicator]

omit m in
theorem grid_past (hx : confined T G) (n : ℕ) (p : ℝ × ℝ) :
    pastOnly p.1.toNNReal (bindRow (gridImpulse n T) p G) := by
  intro s ω y h
  unfold bindRow
  by_cases hs : 0 < s
  · have ht : p.1 ≤ (s:ℝ) :=
      Real.toNNReal_le_iff_le_coe.mp (le_of_not_ge fun h' => h ⟨hs,h'⟩)
    have hp : p + (-(s:ℝ),0) ∉ slab T := by
      intro he
      have h₁ : 0 < p.1 + -(s:ℝ) := he.1.1
      linarith
    rw [gridImpulse,indicator_of_notMem hp,zero_mul]
  · rw [hx _ (fun ht => hs (NNReal.coe_pos.mp ht.1)),mul_zero]

omit [IsFiniteMeasure μ] in
theorem grid_stop (hτ : IsStoppingTime F τ) (hx : confined T X)
    {q : ℝ × Ω × ℝ → ℝ}
    (r : GridRow D S hK μ n T X (emit A ξ γ q X)) :
    UntilGrid D S hK μ n T (alive τ) (clip τ X) (emit A ξ γ q (clip τ X)) := by
  filter_upwards [r] with p hp
  intro ht
  obtain ⟨V,hv,he⟩ := read_clip (hp ht) (grid_past (emit_confined _ _ _ _ hx) n p) hτ
  rw [bind_clip]
  refine ⟨V,hv,?_⟩
  filter_upwards [he] with ω hw
  constructor
  · intro h
    unfold row clip
    split_ifs with hs
    · exact (hw h).symm
    · exact (hs ⟨Real.toNNReal_pos.mpr ht.1.1,h⟩).elim
  · intro h
    unfold row clip
    split_ifs with hs
    · exact (h hs.2).elim
    · rfl

end Unified.Laplace30.MarkedGrid
