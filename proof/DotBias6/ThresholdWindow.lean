import DotBias6.PrefixWindow
open MeasureTheory ProbabilityTheory Set Filter Topology Real SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable Unified.Stable.Laplace Unified.BridgeScale
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d c : ℝ} {s t T : ℝ≥0} {B : ℝ≥0 × Ω → ℝ} {w : ℝ}
  [F.IsComplete P] [F.IsRightContinuous]


theorem ordered_mass_jumps_on_window (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, let M := massDifference X Y ω;
      (∀ p : Point, D.N ω {p} ≠ 0 →
        M p.1 - Function.leftLim M p.1 = p.2.2 * regularGap A ξ γ u v ω p.1 p.2.1) ∧
      (∀ t : ℝ≥0, 0 < t → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        M t - Function.leftLim M t = 0) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ T → Function.leftLim M t ≤ M t) := by
  have hγ0 := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans hγ.1
  have hzero := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [hx.paths.cadlag,hy.paths.cadlag,mass_jumps_l28 hx,mass_jumps_l28 hy,
    atoms_through D hx.paths hy.paths ho,D.all_atoms_positive,hzero] with ω hX hY hu hv hw hp hz
  intro M
  have hj (p : Point) (h : D.N ω {p} ≠ 0) :
      M p.1 - Function.leftLim M p.1 = p.2.2 * regularGap A ξ γ u v ω p.1 p.2.1 := by
    have ht : 0 < p.1 := by
      apply pos_of_ne_zero
      intro he
      have hs : {p} ⊆ {q : Point | q.1 = 0} := singleton_subset_iff.mpr he
      exact h (measure_mono_null hs hz)
    unfold M
    rw [massDifference_jump hX hY ht, hu.1 p h ht, hv.1 p h ht, regularGap, mul_sub]
  have hn (t : ℝ≥0) (ht : 0 < t) (he : ∀ p : Point, p.1 = t → D.N ω {p} = 0) :
      M t - Function.leftLim M t = 0 := by
    unfold M
    rw [massDifference_jump hX hY ht, hu.2 t ht he, hv.2 t ht he, sub_zero]
  refine ⟨hj,hn,fun t ht hT => sub_nonneg.mp ?_⟩
  by_cases he : ∀ p : Point, p.1 = t → D.N ω {p} = 0
  · exact (hn t ht he).ge
  push Not at he
  obtain ⟨p,rfl,hp'⟩ := he
  rw [hj p hp']
  exact mul_nonneg (hp p hp').le (regular_gap_bounds (A := A) (u := u) (v := v)
    (s := p.1) (ω := ω) (y := p.2.1) hξ hγ0 hγ.2.le (hw p hp' ht hT)).1


theorem test_compensator_on_window (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {k : Ω × Point → ℝ} (hk : MarkedPredictable F k) (h01 : ∀ z, k z = 0 ∨ k z = 1) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂D.N ω ∂Bias.law P (ratio X Y d) T) =
      ∫⁻ ω, ∫⁻ p in before T,
        ENNReal.ofReal ((1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1) * k (ω,p))
          ∂intensity a ∂Bias.law P (ratio X Y d) T := by
  let R := relative A ξ γ X Y u v
  let Q := Bias.law P (ratio X Y d) T
  let f := fun z : (ℝ≥0 × Ω) × ℝ × ℝ => ENNReal.ofReal (k (z.1.2,z.1.1,z.2))
  have mc := weak_compensator_through ha hA hξ hγ hx hy ho hd he
  haveI : IsProbabilityMeasure Q := mc.1
  have hc := (mc.2 f (Measurable.ennreal_ofReal hk)).2
  have hm := ((jumpFactor_pred_l28 ha hx hy).measurable.mul hk.measurable).ennreal_ofReal
  refine hc.trans ?_
  erw [← lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr ?_
  rintro ⟨ω,p⟩
  change ENNReal.ofReal (jumpFactor A ξ γ X Y u v (ω,p)) * ENNReal.ofReal (k (ω,p)) =
    ENNReal.ofReal (jumpFactor A ξ γ X Y u v (ω,p) * k (ω,p))
  rcases h01 (ω,p) with h|h <;> simp [h]


theorem threshold_count_on_window
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hB : Measurable[F.predictable] B) (hw : 0 ≤ w) :
    let R := relative A ξ γ X Y u v
    let Q := Bias.law P (ratio X Y d) T
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R B w (ω,p)) ∂D.N ω ∂Q) ≤
      ENNReal.ofReal (exp (-(a.val-1)*w)) *
        ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R B 0 (ω,p)) ∂D.N ω ∂Q := by
  intro R Q
  have hc (c : ℝ) := test_compensator_on_window ha hA hξ hγ hx hy ho hd he
    (jumpTest_pred_l28 ha hx hy hB c) (fun z => by unfold jumpTest exceed; split <;> simp)
  let f := fun c (z : Ω × Point) => ENNReal.ofReal
    (jumpFactor A ξ γ X Y u v z * jumpTest R B c z)
  have hm (c : ℝ) (ω : Ω) : Measurable (fun p => f c (ω,p)) :=
    ((jumpFactor_pred_l28 ha hx hy).measurable.mul
      (jumpTest_pred_l28 ha hx hy hB c).measurable).ennreal_ofReal.comp measurable_prodMk_left
  erw [hc w,hc 0,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  change (∫⁻ p in before T, f w (ω,p) ∂intensity a) ≤
    ENNReal.ofReal (exp (-(a.val-1)*w)) * ∫⁻ p in before T, f 0 (ω,p) ∂intensity a
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  rw [Control.before_intensity,lintegral_prod _ (hm w ω).aemeasurable,
    lintegral_prod _ (hm 0 ω).aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  erw [lintegral_prod _ ((hm w ω).comp measurable_prodMk_left).aemeasurable,
    lintegral_prod _ ((hm 0 ω).comp measurable_prodMk_left).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => exceed_rate a (B (s,ω)) (r := R ω s y) hw (relative_nonneg ω s y)


#print axioms ordered_mass_jumps_on_window
#print axioms threshold_count_on_window
end DotBias6
