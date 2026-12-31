import DM34Equation

/-! The predictable field is the staircase of actual left limits. There is
no left-limit substitution at the terminal test time. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}
open Unified.Theory11
variable {W : Ω → Theory11.Path (sites n)} {M : Model (sites n)}
    {v : Theory11.State (sites n)}

def meshField (W : Ω → Theory11.Path (sites n)) : ℝ≥0 → Ω → ℝ → ℝ :=
  cellField (fun s ω => pre (W ω) s)

variable (h : After M N (fun _ => 0) (T+T) K (fun _ => v) W)

include h in
theorem mesh_pred (hn : 0 < n) : PredictableField F (meshField W) :=
  field_pred (fun i => (measurable_pi_apply i).comp h.pred) hn

include h in
theorem left_plane :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ Theory12.slab T →
      ∀ᵐ ω ∂P, pre (W ω) p.1.toNNReal = W ω p.1.toNNReal := by
  have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hp : ∀ᵐ t ∂(clockMeasure.map NNReal.toReal),
      ∀ᵐ ω ∂P, pre (W ω) t.toNNReal = W ω t.toNNReal := by
    rw [he.ae_map_iff]
    simpa only [Real.toNNReal_coe] using left_eq h
  rw [clockMeasure,he.map_comap,NNReal.range_coe,ae_restrict_iff' measurableSet_Ici] at hp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with p he' hm
  exact he' hm.1.1.le

def onePart (T : ℝ≥0) (W : Ω → Theory11.Path (sites n)) (j : sites n) (z : ℝ × Ω × ℝ) :=
  (tile n j.val).indicator (fun _ =>
    if z.1 ∈ Ioo 0 (T : ℝ) then pre (W z.2.1) z.1.toNNReal j else 0) z.2.2

include h in
theorem part_mem (size : ∃ G, Covers P W 0 (T+T) G) (j : sites n) :
    MemLp (onePart T W j) 2 (planeNoise P) := by
  have hp := h.pred.mono (predictable_le_ambient F) le_rfl
  have hm : Measurable (onePart T W j) := by
    apply Measurable.ite (measurable_snd.snd (show MeasurableSet (tile n j.val)
      from measurableSet_Ico)) _ measurable_const
    apply Measurable.ite (measurable_fst measurableSet_Ioo) _ measurable_const
    exact (measurable_pi_apply j).comp
      (hp.comp (measurable_fst.real_toNNReal.prodMk measurable_snd.fst))
  obtain ⟨G,hG⟩ := size
  have hL := left_control (s := 0) (X := W) (Y := 0)
    (ae_of_all P fun ω => ⟨h.paths ω, IsCadlag.const⟩) (le_refl (T+T)) j hG hG
  have ht : Integrable ((Ioo 0 (T : ℝ)).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by rw [Real.volume_Ioo]; finiteness))
  have hy : Integrable ((tile n j.val).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by rw [Real.volume_Ico]; finiteness))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine (ht.mul_prod (hG.1.mul_prod hy)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae hL)] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases ht' : z.1 ∈ Ioo 0 (T : ℝ)
  · by_cases hy' : z.2.2 ∈ tile n j.val
    · have hs : z.1.toNNReal ∈ Ioc 0 (T+T) := by
        refine ⟨Real.toNNReal_pos.mpr ht'.1,le_trans ?_ (le_self_add (a := T) (b := T))⟩
        simpa only [Real.toNNReal_coe] using Real.toNNReal_mono ht'.2.le
      simpa [onePart,ht',hy'] using (hz.2.2 _ hs).2
    · simp [onePart,hy']
  · simp [onePart,ht']

include h in
theorem mesh_mem (hn : 0 < n) (size : ∃ G, Covers P W 0 (T+T) G) :
    MemLp (frame T (meshField W)) 2 (planeNoise P) := by
  refine (memLp_finsetSum Finset.univ (f := onePart T W)
    (fun j _ => part_mem h size j)).ae_eq (ae_of_all _ fun z => ?_)
  rw [frame_value]
  by_cases ht : z.1 ∈ Ioo 0 (T:ℝ)
  · simp only [onePart,ht,ite_true,meshField,cellField]
    exact step_single hn _ _
  · simp [onePart,ht,Set.indicator]

end Unified.Laplace30.DualOrder.Mesh
