import L44.RawPair

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

variable {θ : ℝ}

theorem raw_rows (T : ℝ≥0) : ∃ θ, Rows (box T univ) θ (spread freeK 0) := by
  have hf : IsFiniteMeasure (ticks T) := by
    constructor
    have h := congrArg (fun μ : Measure ℝ => μ univ) (ticks_map T)
    simp only [Measure.map_apply NNReal.continuous_coe.measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ] at h
    rw [h,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have h0 (p : ST) : Integrable (spread freeK 0 p) ((ticks T).prod volume) := by
    have h : Measurable (spread freeK 0 p) := (spread_meas free_meas 0).comp measurable_prodMk_left
    refine (integrable_prod_iff h.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun t => (spread_space 0 p t).1,?_⟩
    simp only [Real.norm_of_nonneg (spread_nn _ _ _),(spread_space 0 p _).2]
    have hm : Measurable (elapsed 0 p.1) := by
      unfold elapsed
      apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
      fun_prop
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with t
    by_cases hp : p.1 < t <;> simp [elapsed,hp]
  refine ⟨∫ _ : ℝ≥0, (1:ℝ) ∂ticks T,spread_meas free_meas 0,spread_nn 0,?_,?_⟩
  · intro p
    rw [box_ticks]
    exact h0 p
  intro p
  rw [box_ticks,integral_prod _ (h0 p)]
  refine integral_mono (h0 p).integral_prod_left (integrable_const _) ?_
  intro t
  change (∫ x : ℝ, spread freeK 0 p (t,x)) ≤ 1
  rw [(spread_space 0 p t).2]
  by_cases hp : p.1 < t <;> simp [elapsed,hp]

theorem raw_killed_rows (V : Theory10.Window) (T : ℝ≥0) :
    ∃ θ, Rows (box T univ) θ (spread (V.density Wiener) 0) := by
  obtain ⟨θ,h⟩ := raw_rows T
  exact ⟨θ,h.of_le (spread_meas (V.density_meas Wiener) _) (spread_le V _)⟩

omit [IsProbabilityMeasure P] m in
theorem force_mem (hk : Rows (box T univ) θ (spread K 0))
    (ξ : Law Ω) {ω : Ω} (hq : Integrable (fun x => q (ω,x)) (box T univ)) :
    Integrable (initialSource K 0 T ξ q ω) (box T univ) := by
  have hm : Measurable (fun x : ℝ => ((0:ℝ≥0),x)) := measurable_const.prodMk measurable_id
  have hc : Integrable (fun _ : ℝ => (1:ℝ)) (ξ ω).toMeasure := integrable_const _
  have hi : Integrable (birth K 0 (ξ ω)) (box T univ) := ((hk.pull hm).prod hc).integral_prod_right
  exact hi.add (hk.prod hq).integral_prod_right

omit [IsProbabilityMeasure P] m in
theorem emissions_mem (hk : Rows (box T univ) θ (spread K 0))
    (ξ : Law Ω) {ω : Ω} {N : Measure Point}
    (hq : Integrable (fun x => q (ω,x)) (box T univ))
    (hfin : N (Ioc 0 T ×ˢ U ×ˢ Ioc δ M) < ∞)
    (hi : IntegrableOn (deposit c u ω) (Ioc 0 T ×ˢ U ×ˢ Ioc δ M) N) :
    Integrable (origins N K 0 T U δ M c u ξ q ω) (box T univ) := by
  have hf : IsFiniteMeasure (N.restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  exact (force_mem hk ξ hq).add ((hk.pull hm).prod hi).integral_prod_right

include hu hb hc in
theorem rawField_l1 (hd : 0 < δ) (hp : PredictableField F u) (hs : Square P T univ u)
    (hq : Density F P T q) (hk : ∃ θ, Rows (box T univ) θ (spread K 0))
    (he : RawField D K T U δ M c u ξ q) :
    ∀ᵐ ω ∂P, Integrable (vecTest u ω) (box T univ) := by
  obtain ⟨_,h⟩ := hk
  filter_upwards [he,hq.mass,marks_finite D hu hb T hd M,deposit_mem D hu hb hc hd M hp hs,
    charge_mem hu hb hc a δ hp hs] with ω hw hwq hf hj hi
  exact ((emissions_mem h ξ hwq hf hj).sub (h.prod hi).integral_prod_right).congr
    (hw.mono fun _ h' => h'.symm)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.raw_rows
#print axioms Unified.DotTakeover.L44.raw_killed_rows
#print axioms Unified.DotTakeover.L44.rawField_l1
