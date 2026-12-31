import Unified.Local20.SingleNoise

/-! A signed adapted density with locally finite mass enters the
predictable Picard map. The noise coordinates use only past marks. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Past (test cutoff)
open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

theorem late (η : ℝ≥0) (n : ℕ) (q : Plane) {s : ℝ≥0} (ht : cutoff n q < s)
    (z : ℝ) : ⟪test n q,discount η (Conv.atom 1 s z)⟫_ℝ = 0 := by
  rw [Past.test_eq]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (discount_ae η (Conv.atom 1 s z)),
    ae_restrict_of_ae (ae_mono slab_le (Conv.atom_ae 1 s z))] with p hp he ha
  have hd : |p.1 - q.1| ≤ Past.radius n := by
    rw [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq] at hp
    exact (max_le_iff.mp hp).1
  have hq : q.1 + Past.radius n ≤ (s:ℝ) := Real.toNNReal_le_iff_le_coe.mp ht.le
  have h : ¬ (s:ℝ) < p.1 := by linarith [(abs_le.mp hd).2]
  rw [he]
  change w η p * Conv.atom 1 s z p = 0
  rw [ha,ite_eq_right (fun hh => h hh.1),mul_zero]

omit [F.IsRightContinuous] in
theorem known_mix {g : Ω → Field} (η : ℝ≥0)
    (hm : Measurable (Function.uncurry g))
    (ha : ∀ s : ℝ≥0, s ≤ 1 → ∀ y, Measurable[F s] (fun ω => g ω (s,y)))
    (hi : ∀ᵐ ω ∂P, Integrable (g ω) slab) :
    Known F (fun ω => discount η (mix slab id (g ω))) := by
  intro n q
  let f := fun y => ⟪test n q,discount η (heatAtom y)⟫_ℝ
  have hf : Measurable f :=
    (show Continuous (fun x : Hilbert => ⟪test n q,x⟫_ℝ) by fun_prop).measurable.comp
      ((discount η).continuous.measurable.comp heatAtom_meas)
  let G := fun z : Ω × Plane => g z.1 z.2 * f z.2
  have hG : Measurable G := hm.mul (hf.comp measurable_snd)
  have hA : ∀ᵐ y ∂slab, Measurable[F (cutoff n q)] (fun ω => G (ω,y)) := by
    filter_upwards [slab_time_ae] with y hy
    rcases le_or_gt y.1.toNNReal (cutoff n q) with h|h
    · have ht : y.1.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hy.2)
      have hv := (ha y.1.toNNReal ht y.2).mono (F.mono h) le_rfl
      simp only [Real.coe_toNNReal _ hy.1,Prod.mk.eta] at hv
      exact hv.mul_const (f y)
    · have hz : f y = 0 := late η n q h y.2
      simp only [G,hz,mul_zero]
      exact measurable_const
  let V := fun ω y => g ω y • heatAtom y
  have hV : ∀ᵐ ω ∂P, Integrable (V ω) slab :=
    hi.mono fun _ hw => mix_int measurable_id hw
  have he (ω y) : ⟪test n q,discount η (V ω y)⟫_ℝ = G (ω,y) := by
    simp only [V,G,f,map_smul,real_inner_smul_right]
  have hI : ∀ᵐ ω ∂P, Integrable (fun y => G (ω,y)) slab := by
    filter_upwards [hV] with ω hw
    exact (((discount η).integrable_comp hw).const_inner (𝕜 := ℝ) (test n q)).congr
      (ae_of_all _ (he ω))
  refine complete_meas (P := P) (adapted_integral hG hA hI) ?_
  filter_upwards [hV] with ω hw
  change ⟪test n q,discount η (∫ y, V ω y ∂slab)⟫_ℝ = _
  rw [← (discount η).integral_comp_comm hw,
    ← integral_inner ((discount η).integrable_comp hw)]
  exact integral_congr_ae (ae_of_all _ (he ω))

omit [F.IsRightContinuous] [IsProbabilityMeasure P] [F.IsComplete P] in
theorem sections {g : Ω → Field} (pg : Tail.Pred F (readField g))
    (s : ℝ≥0) (y : ℝ) : Measurable[F s] (fun ω => g ω (s,y)) := by
  let : MeasurableSpace Ω := F s
  exact (show PredictableField F (readField g) from pg).measurable_section s |>.comp
    (measurable_id.prodMk measurable_const)

theorem known_image (η : ℝ≥0) (hs : MeasurableSet S)
    (pg : Tail.Pred F (readField (linearInput b (view H))))
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 (rawDriver (linearInput b (view H))) ω ≠ ∞)
    (j : Tail.Jump d D (rawDriver (linearInput b (view H))) 0 1 (region S) L) :
    Known F (image η L 1) := by
  intro n q
  let s := cutoff n q
  let G := fun t ω y => ⟪test n q,emit η b H t ω y⟫_ℝ
  have hi := scalar_discount η (raw_pred pg) hs hf j (test n q)
  have hzero : (futureSet s univ).indicator (part S G) = 0 := by
    funext z
    by_cases hz : z ∈ futureSet s (univ : Set Ω)
    · rw [indicator_of_mem hz]
      simp [G,part,markedSlice,indicator,emit,rawDriver,real_inner_smul_right,late η n q hz.1]
    · exact indicator_of_notMem hz _
  have h1 := hi.after s
  have h2 := hi.sub hi
  rw [sub_self] at h2
  change Compensated D ((futureSet s univ).indicator (part S G)) _ at h1
  rw [hzero] at h1
  have hm : Measurable[F s] (fun ω => ⟪test n q,image η L (min s 1) ω⟫_ℝ) :=
    (show Continuous (fun x : Hilbert => ⟪test n q,x⟫_ℝ) by fun_prop).measurable.comp
      ((discount η).continuous.measurable.comp
        ((j.1 (min s 1)).mono (F.mono (min_le_left ..)) le_rfl))
  refine complete_meas (P := P) hm ?_
  filter_upwards [h1.unique h2] with ω hw
  exact sub_eq_zero.mp (by simpa [image] using hw 1)

end Unified.Local20.Single
