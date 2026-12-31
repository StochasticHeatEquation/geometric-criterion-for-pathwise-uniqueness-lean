import Unified.Local20.CapPhysical
import Unified.ConvPair

/-! Exact physical input in the free heat equation on the unit window. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

def source (q : ℝ≥0 × ℝ → ℝ) (p : Plane) :=
  ∫ z, q z * heatKernel (p.1 - z.1) (z.2 - p.2) ∂box p.1.toNNReal univ

def pull (q : ℝ≥0 × ℝ → ℝ) (y : Plane) := q (y.1.toNNReal,y.2)

theorem pull_eq (q : ℝ≥0 × ℝ → ℝ) : pull q ∘ embed = q := by
  ext ⟨s,x⟩
  simp [pull,embed]

theorem pull_int {q : ℝ≥0 × ℝ → ℝ} (hi : Integrable q (box 1 univ)) :
    Integrable (pull q) slab := by
  rw [unit_slab,← map_box,embedding.integrable_map_iff,pull_eq]
  exact hi

theorem pull_meas {q : ℝ≥0 × ℝ → ℝ} (hm : Measurable q) : Measurable (pull q) :=
  hm.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)

theorem source_eq {q : ℝ≥0 × ℝ → ℝ} (hm : Measurable q) (hi : Integrable q (box 1 univ)) :
    (mix slab id (pull q) : Field) =ᵐ[slab] source q := by
  filter_upwards [mix_repr measurable_id (pull_meas hm) (pull_int hi),slab_interior] with y he hy
  rw [he,unit_slab,← box_integral,source]
  have hr : (box 1 univ).restrict (Iic y.1.toNNReal ×ˢ univ) =
      box y.1.toNNReal univ := by
    rw [box,Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ),box]
    have ht : y.1.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hy.2.le)
    congr 1
    ext z
    simp
    grind
  rw [← hr]
  have he' (p : ℝ≥0 × ℝ) : K 0 (embed p) y = heatKernel (y.1 - p.1) (p.2 - y.2) := by
    change (if max (p.1:ℝ) 0 < y.1 then
        Real.exp (-0 * (y.1 - max (p.1:ℝ) 0)) *
          heatKernel (y.1 - max (p.1:ℝ) 0) (p.2-y.2) else 0) = _
    rw [max_eq_left (NNReal.coe_nonneg _)]
    split
    · simp
    · rename_i h
      rw [heatKernel,ite_eq_right (mt sub_pos.mp h)]
  simp_rw [id_eq,he',show ∀ z, pull q (embed z) = q z from congrFun (pull_eq q)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hl : ¬ (z.1:ℝ) < y.1 := by
    intro h
    apply hz
    exact ⟨NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hy.1.le]; exact h.le),mem_univ _⟩
  simp [heatKernel,mt sub_pos.mp hl]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : Cut}
    {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {U : Set ℝ} {b : Ω → Field} {B R : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {W : Ω → Conv.Space} {G : Ω → Field} {Z : ℝ≥0 → Ω → Conv.Space}

theorem physical_positive (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Coefficient P B b) (hs : Supported P R b) (pb : Tail.Pred F (readField b))
    (hu : ∀ (s : ℝ≥0) ω y, y ∉ U → b ω (s,y) = 0)
    (p : PredictableField F H)
    (hf : ∀ᵐ ω ∂P, MemLp (fun z : ℝ≥0 × ℝ => H z.1 ω z.2) 2 (box 1 univ))
    (hw : ∀ᵐ ω ∂P, Input (W ω)) (hg : ∀ᵐ ω ∂P, (W ω : Field) =ᵐ[slab] G ω)
    (j : Tail.Jump d D (drive b H) 0 1 (active U k) Z)
    (u : ∀ᵐ ω ∂P, ∀ᵐ y ∂Clock.spaceTime 1, view H ω y = G ω y +
        (Z 1 ω - drift a U k.hi b H ω : Conv.Space) y) : Positive P (view H) := by
  apply positive hB hR hb hs pb p _ hw (active_jump hu j)
  · filter_upwards [hg,u] with ω h1 h2
    rw [← unit_slab,drift_eq hu] at h2
    filter_upwards [h1,h2,ae_mono slab_le (Lp.coeFn_add (W ω)
      (Z 1 ω - potential a k.hi (linearInput b (view H) ω)))] with y hy he ha
    rw [ha,Pi.add_apply,hy,← he]
  · filter_upwards [hf] with ω hi
    rw [unit_slab,← map_box,embedding.memLp_map_measure_iff]
    simpa [Function.comp_def,view,Couple.Lip.slice,embed] using hi

end Unified.Local20.Cap
