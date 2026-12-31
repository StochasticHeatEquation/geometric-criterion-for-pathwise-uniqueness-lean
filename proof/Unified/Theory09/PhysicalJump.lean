import Unified.Theory09.PairJump

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Stable.Index} {D : Stable.MarkedPRM ι P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ h M : ℝ} {A : ℝ → ℝ} {K : ℝ → ℝ → ℝ}

/-- In the physical mark coordinates b already includes the noise amplitude. -/
def physicalJump (u : Paths.Field Ω) (w A : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (p : ((Ω × ℝ) × ℝ) × ℝ) :=
  pairIncrement A K (fun y => w y * leftField u p.1.1 y) p.1.2 (w p.1.2 * p.2)

omit m in
theorem physicalJump_eq (γ : ℝ) (u : Paths.Field Ω) (w A : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (ω : Ω) (t : ℝ≥0) (y r : ℝ) :
    physicalJump u w A K (((ω,t),y), (u t ω y : ℝ)^γ * max r 0) =
      pairJump γ u w A K (ω,t,y,r) := by
  simp only [physicalJump,pairJump,Stable.markField,leftField,Real.toNNReal_coe,mul_assoc]

theorem physicalJump_measurable (hu : Paths.PredictableField F.predictable u)
    {w : ℝ → ℝ} (hw : Measurable w) (hA : Measurable A) (hk : Measurable (Function.uncurry K)) :
    Measurable (physicalJump u w A K) :=
  measurable_increment (v := fun p : ((Ω × ℝ) × ℝ) × ℝ =>
    fun y => w y * leftField u p.1.1 y) hA hk
    ((hw.comp measurable_snd).mul
      ((measurable_leftField hu).comp (measurable_fst.fst.fst.prodMk measurable_snd)))
    measurable_fst.snd ((hw.comp measurable_fst.snd).mul measurable_snd)

/-- The physical split for the concrete two-point increment. There are no
pathwise growth, measurability or integrability assumptions on the increment. -/
theorem physicalJump_split [F.IsRightContinuous] [F.IsComplete P]
    (S : Stable.Solution D γ μ X u) (ha : 0 < a) (hh : a ≤ h)
    (k x : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) (hm : 0 ≤ M) (hAm : Measurable A)
    (hA : ∀ z, 0 ≤ z → |A z| ≤ M*z)
    (hd : ∀ z r, 0 ≤ z → 0 ≤ r → |A (z+r) - A z| ≤ M*r)
    (hK : Measurable (Function.uncurry K)) (hk : ∀ y z, |K y z| ≤ 1) :
    let w := weight h k x
    let j := ι.val*γ
    let ν := ((stopped P (shapeStop X u a j n T t)).prod volume).prod (Stable.marks ι)
    let r := fun p : ((Ω × ℝ) × ℝ) × ℝ => fraction u w p.1 * p.2
    let J := physicalJump u w A K
    IntegrableOn (fun p => rate u j p.1 * J p ^ 2) {p | r p ≤ 1} ν ∧
    IntegrableOn (fun p => rate u j p.1 * |J p|) {p | 1 < r p} ν := by
  intro w j ν r J
  obtain ⟨d,B,hd',hB,hw⟩ := stopped_window S.paths ha hh j |x| k hn T t
  have hw₀ := weight_nonneg (ha.trans_le hh) k x
  refine shape_raw_split ι S.paths ha hh γ k x hn T t (M := 5*M*(B*n))
    (by positivity) J (physicalJump_measurable S.paths.predictable
      (weight_measurable (ha.trans_le hh) k x) hAm hK).aestronglyMeasurable ?_
  have he := Measure.quasiMeasurePreserving_fst (μ := stopped P (shapeStop X u a j n T t))
    (ν := (volume : Measure ℝ))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he.ae hw),
    Measure.quasiMeasurePreserving_snd.ae (marks_pos ι)] with p hp hb
  obtain ⟨hz,hq⟩ := hp h ⟨hh,le_rfl⟩ x le_rfl
  have hz' : 0 < weightedMass u w p.1.1 := hd'.trans_le hz.1
  have hr : 0 ≤ r p := mul_nonneg (hq p.1.2).1 hb.le
  have hu (y) : 0 ≤ w y * leftField u p.1.1 y := mul_nonneg (hw₀ y) (NNReal.coe_nonneg _)
  refine (pairIncrement_le hm hA hd hk hu p.1.2 (mul_nonneg (hw₀ p.1.2) hb.le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ 5*M by positivity)) hr)
  change 5*M*(w p.1.2 * p.2) ≤ 5*M*weightedMass u w p.1.1 *
    (w p.1.2 / weightedMass u w p.1.1 * p.2)
  rw [mul_assoc (5*M),← mul_assoc (weightedMass u w p.1.1),mul_div_cancel₀ _ hz'.ne']

end Unified.Theory09
