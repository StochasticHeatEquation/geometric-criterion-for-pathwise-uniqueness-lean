import Unified.Theory12.Observe

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

theorem reads_integral_sq {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {X : Z → Ω → ℝ} {H : Z → ℝ × Ω × ℝ → ℝ}
    (h : ∀ t, Reads W (X t) (H t))
    (hx : Measurable (Function.uncurry X)) (hh : Measurable (Function.uncurry H))
    (hb : Integrable (fun p => (Function.uncurry H p)^2) (ν.prod (planeNoise P))) :
    Reads W (fun ω => ∫ t, X t ω ∂ν) (fun z => ∫ t, H t z ∂ν) := by
  let K := (elementarySubspace P F).topologicalClosure
  choose A hA hB using h
  have hi : ∀ t, MemLp (H t) 2 (planeNoise P) := fun t => (Lp.memLp (A t).val).ae_eq (hB t).symm
  have hm : StronglyMeasurable (fun t => (A t).val) := by
    have eq : (fun t => (A t).val) = fun t => (hi t).toLp _ :=
      funext fun t => Lp.ext ((hB t).symm.trans (hi t).coeFn_toLp.symm)
    rw [eq]
    exact Parametric.sections hh hi
  have hs : StronglyMeasurable A := by
    have hp := K.orthogonalProjectionOnto.continuous.comp_stronglyMeasurable hm
    convert hp using 1
    exact funext fun t => (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (A t)).symm
  have ha : Integrable A ν := by
    refine MemLp.integrable (q := 2) one_le_two ?_
    apply (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr
    refine hb.integral_prod_left.congr (ae_of_all _ fun t => ?_)
    change (∫ z, H t z ^ 2 ∂planeNoise P) = ‖(A t).val‖ ^ 2
    rw [lp_square]
    exact integral_congr_ae ((hB t).pow_const 2)
  refine ⟨∫ t, A t ∂ν,?_,?_⟩
  · have hx' := Parametric.integral_ae ((closureIntegral W).toContinuousLinearMap.integrable_comp ha)
      hx hA
    rw [← (closureIntegral W).integral_comp_comm]
    exact hx'
  · have hh' := Parametric.integral_ae (K.subtypeL.integrable_comp ha) hh hB
    rw [K.subtypeL.integral_comp_comm ha] at hh'
    exact hh'


theorem reads_ae_integral {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {X : Z → Ω → ℝ} {H : Z → ℝ × Ω × ℝ → ℝ}
    (h : ∀ᵐ t ∂ν, Reads W (X t) (H t))
    (hx : Measurable (Function.uncurry X)) (hh : Measurable (Function.uncurry H))
    (hb : Integrable (fun p => (Function.uncurry H p)^2) (ν.prod (planeNoise P))) :
    Reads W (fun ω => ∫ t, X t ω ∂ν) (fun z => ∫ t, H t z ∂ν) := by
  classical
  let b := toMeasurable ν {t | ¬ Reads W (X t) (H t)}
  have ha : ∀ᵐ t ∂ν, t ∉ b := by
    rw [ae_iff]
    simpa [b] using (show ν {t | ¬ Reads W (X t) (H t)} = 0 from h)
  have hm : MeasurableSet b := measurableSet_toMeasurable _ _
  let Y (t : Z) (ω : Ω) := if t ∈ b then 0 else X t ω
  let G (t : Z) (z : ℝ × Ω × ℝ) := if t ∈ b then 0 else H t z
  have he (t) : Reads W (Y t) (G t) := by
    by_cases ht : t ∈ b
    · simpa only [Y,G,ite_eq_left ht] using reads_zero (P := P) W
    · have hh : Reads W (X t) (H t) :=
        Classical.byContradiction fun hk => ht (subset_toMeasurable ν {t | ¬ Reads W (X t) (H t)} hk)
      simpa only [Y,G,ite_eq_right ht] using hh
  have hi : Integrable (fun p => (Function.uncurry G p)^2) (ν.prod (planeNoise P)) := by
    apply hb.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
    simp only [Function.uncurry,G,ite_eq_right hp]
  refine reads_congr (reads_integral_sq he
    (Measurable.ite (hm.preimage measurable_fst) measurable_const hx)
    (Measurable.ite (hm.preimage measurable_fst) measurable_const hh) hi)
    (ae_of_all _ fun ω => integral_congr_ae ?_) (ae_of_all _ fun z => integral_congr_ae ?_)
  · exact ha.mono fun _ ht => (ite_eq_right ht).symm
  · exact ha.mono fun _ ht => (ite_eq_right ht).symm

theorem reads_closed {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    {H : ℕ → ℝ × Ω × ℝ → ℝ} {G : ℝ × Ω × ℝ → ℝ}
    (h : ∀ n, Reads W (X n) (H n))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hi : MemLp G 2 (planeNoise P))
    (hl : Tendsto (fun n => ∫ z, (H n z - G z)^2 ∂planeNoise P) atTop (𝓝 0)) :
    Reads W Y G := by
  have h0 := h
  choose A hA hB using h0
  have ha : Tendsto (fun n => (A n).val) atTop (𝓝 (hi.toLp G)) := by
    apply tendsto_sq_norm
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [lp_square]
    apply integral_congr_ae
    filter_upwards [hB n,hi.coeFn_toLp,Lp.coeFn_sub (A n).val (hi.toLp G)] with z hz hg he
    simp only [he,Pi.sub_apply,hz,hg]
  let B : (elementarySubspace P F).topologicalClosure :=
    ⟨hi.toLp G,isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun n => (A n).property)⟩
  have hb : Reads W (closureIntegral W B) G := ⟨B,EventuallyEq.rfl,hi.coeFn_toLp.symm⟩
  have hm : TendstoInMeasure P X atTop (closureIntegral W B) := by
    exact reads_limit (c := fun _ => 0) (d := 0) tendsto_const_nhds
      (by simpa using h) (by simpa using hb) hl
  obtain ⟨s,hs,he⟩ := hm.exists_seq_tendsto_ae
  refine reads_congr hb ?_ EventuallyEq.rfl
  filter_upwards [hy,he] with ω hw hw'
  exact tendsto_nhds_unique (hw.comp hs.tendsto_atTop) hw'

end Unified.Theory12
