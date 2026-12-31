import Unified.Local18.BoxAccess

/-! A positive site and a vacant interval after the last zoom produce
a physical unit hit. The inputs below are the state-kernel scaling law
and the density change of coordinates, both at one fixed zoom. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

/-- The implication used from 24c8b2aa HitDetector.intervalCrossing. -/
def crossingRule : Prop :=
  ∀ S : Set ℝ, IsClosed S → (∃ x ∈ Ioo (-1:ℝ) 1, x ∈ S) →
    (∃ y ∈ Ioo (-1:ℝ) 1, y ∉ S) → (frontier S ∩ Ioo (-1:ℝ) 1).Nonempty

theorem gap_zero {η : FM} {d : ℝ} (reg : η ∈ regularMeasures)
    (gap : η ∉ occupied d) : readProfile η (d + 1/2) = 0 := by
  let v := recoveredProfile η
  let U := {x : ℝ | v x ≠ 0} ∩ Ioo d (d+1)
  by_contra hn
  have op : IsOpen U :=
    (isClosed_eq v.continuous continuous_const).isOpen_compl.inter isOpen_Ioo
  have pos := op.measure_pos volume ⟨d + 1/2, hn, by constructor <;> linarith⟩
  apply gap
  change 0 < (η : Measure ℝ) (Icc d (d+1))
  rw [recover_spec reg, Paths.densityMeasure]
  apply pos_of_ne_zero
  rw [ne_eq, withDensity_apply_eq_zero v.continuous.measurable.coe_nnreal_ennreal]
  refine ne_of_gt (pos.trans_le (measure_mono ?_))
  rintro y ⟨hy,iy⟩
  exact ⟨fun h => hy (ENNReal.coe_eq_zero.mp h), Ioo_subset_Icc_self iy⟩

def profileScale (F : FM → FM) (b : ℝ) : Prop :=
  ∀ η : FM, η ∈ regularMeasures → ∃ c : ℝ≥0, 0 < c ∧
    (F η : Measure ℝ) = Paths.densityMeasure
      (fun z => c * recoveredProfile η (z * Real.sqrt b + 0))

theorem pair_hit {η : FM} {d b : ℝ} {F : FM → FM} (cross : crossingRule)
    (scale : profileScale F b) (reg : η ∈ regularMeasures)
    (hd : 0 < d) (hs : (d + 1) * Real.sqrt b < 1) (good : F η ∈ goodPair d) :
    η ∈ unitEvent := by
  obtain ⟨c,hc,e⟩ := scale η reg
  let f := fun z => c * recoveredProfile η (z * Real.sqrt b + 0)
  have cf : Continuous f := continuous_const.mul ((recoveredProfile η).continuous.comp
    ((continuous_id.mul continuous_const).add continuous_const))
  have r : F η ∈ regularMeasures := ⟨f,cf,e⟩
  have eq : readProfile (F η) = f :=
    Paths.density_unique (recoveredProfile (F η)).continuous cf ((recover_spec r).symm.trans e)
  have hn : readProfile (F η) 0 ≠ 0 := fun h => good (Or.inl h)
  have hz := gap_zero r (show F η ∉ occupied d from fun h => good (Or.inr h))
  rw [eq] at hn hz
  simp only [f, zero_mul, add_zero] at hn hz
  have pn : recoveredProfile η 0 ≠ 0 := by
    intro he
    exact hn (by rw [he, mul_zero])
  have pz := (mul_eq_zero.mp hz).resolve_left hc.ne'
  rw [unitEvent, mem_ofPred_eq, zero_sub, zero_add]
  apply cross _ (isClosed_eq (NNReal.continuous_coe.comp
    (recoveredProfile η).continuous) continuous_const)
  · refine ⟨(d+1/2) * Real.sqrt b, ⟨by linarith [show 0 ≤ (d+1/2)*Real.sqrt b by positivity],
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg b)) hs⟩, ?_⟩
    exact NNReal.coe_eq_zero.mpr pz
  exact ⟨0, by constructor <;> norm_num, fun h => pn (NNReal.coe_eq_zero.mp h)⟩

/-- Scale the law before the last transition, and scale the physical
terminal measure after that transition. -/
theorem final_zoom {P : Measure FM} {Q R : Kernel FM FM} {F : FM → FM}
    (m : Measurable F) (law : ∀ η, (R η).map F = Q (F η)) :
    (P.map F).bind Q = (P.bind R).map F := by
  apply Measure.ext
  intro S hs
  rw [Measure.bind_apply hs Q.measurable.aemeasurable,
    lintegral_map (Q.measurable_coe hs) m, Measure.map_apply m hs,
    Measure.bind_apply (m hs) R.measurable.aemeasurable]
  apply lintegral_congr
  intro η
  exact (congrArg (fun ρ : Measure FM => ρ S) (law η).symm).trans (Measure.map_apply m hs)

theorem zoom_pair_step {P : Measure FM} {Q R : Kernel FM FM} [IsMarkovKernel Q]
    {F : FM → FM} {μ : FM} {b d : ℝ} (me : MeasurableSet unitEvent) (cross : crossingRule)
    (m : Measurable F) (scale : profileScale F b) (law : ∀ η, (R η).map F = Q (F η))
    (restart : Q μ = P.bind R) (reg : ∀ᵐ η ∂Q μ, η ∈ regularMeasures)
    (hd : 0 < d) (hs : (d + 1) * Real.sqrt b < 1) :
    ((P.map F).bind Q).real (goodPair d) ≤ unitProbability Q μ := by
  rw [final_zoom m law, ← restart, map_measureReal_apply m (goodPair_meas d)]
  refine le_trans ?_ (integral_indicator_one (μ := Q μ) me).symm.le
  exact ENNReal.toReal_mono (measure_ne_top (Q μ) _)
    (measure_mono_ae (reg.mono fun η hη => pair_hit cross scale hη hd hs))

end Unified.Local18
