import Unified.Local18.BoxLower
import Unified.Local18.ShapeBox

/-! Uniformize local access on compact shapes by a finite subcover.
Only a two-test neighbourhood at the earlier time occurs in the input.
No continuity or pointwise positivity of the boundary detector is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

def localAccess (P : FM → Measure FM) (L : ℝ) (O : Set FM) : Prop :=
  ∀ s ∈ shapeBox L, ∃ U ∈ 𝓝[shapeBox L] s, ∃ p : ℝ, 0 < p ∧
    ∀ μ ∈ box L, shape L μ ∈ U → p ≤ (P μ).real O

theorem uniform_local_access {L : ℝ} (hl : 0 < L) {P : FM → Measure FM} {O : Set FM}
    (access : localAccess P L O) : ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ box L, p ≤ (P μ).real O := by
  classical
  rcases (box L).eq_empty_or_nonempty with he | ⟨μ,hm⟩
  · exact ⟨1,one_pos,by simp [he]⟩
  choose U hu rest using access
  choose p hp lower using rest
  obtain ⟨t,cover⟩ := (shape_compact L).elim_nhdsWithin_subcover' U hu
  obtain ⟨s,hs,_⟩ := mem_iUnion₂.mp (cover (shape_mem hl hm))
  obtain ⟨a,ha,minimal⟩ := t.exists_min_image (fun x => p x.val x.property) ⟨s,hs⟩
  refine ⟨p a.val a.property, hp a.val a.property, ?_⟩
  intro ν hν
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (cover (shape_mem hl hν))
  exact (minimal x hx).trans (lower x.val x.property ν hν h)

def shapeAccess (K : ℝ≥0 → Kernel FM FM) (F : ℝ → FM → FM) : Prop :=
  ∀ b ∈ delays, ∀ L : ℝ, 0 < L → (box L).Nonempty → ∀ m e : ℝ, 0 < m → 0 < e →
    localAccess (fun μ => (K (1-b).toNNReal μ).map (F b)) L
      (nearTest (atomicTarget m) siteTest e)

theorem reach_from_shapes {K : ℝ≥0 → Kernel FM FM} [∀ t, IsMarkovKernel (K t)]
    {F : ℝ → FM → FM} (zoom : ZoomInputs K F) (access : shapeAccess K F) :
    targetReach K F := by
  intro b hb L hl M δ hm hδ
  rcases (box L).eq_empty_or_nonempty with he | ne
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨p,hp,h⟩ := uniform_local_access hl
    (access b hb L hl ne (M+δ/2) (δ/2) (by positivity) (half_pos hδ))
  refine ⟨p,hp,fun μ hμ => ?_⟩
  have : IsProbabilityMeasure ((K (1-b).toNNReal μ).map (F b)) :=
    (Measure.isProbabilityMeasure_map_iff (zoom.meas b hb).aemeasurable).mpr inferInstance
  exact (h μ hμ).trans (measureReal_mono (atomic_near_subset hm hδ))

theorem canonical_shape_lower.{v} {K : ℝ≥0 → Kernel FM FM} {F : ℝ → FM → FM}
    {k γ C A R : ℝ} (sol : canonicalData.{v} K γ)
    (zoom : ZoomInputs K F) (access : shapeAccess K F)
    (bands : positiveBands (K 1) k γ C) (surv : positiveSurvival (K 1) A R)
    (ha : 0 ≤ A) (hr : 0 < R) (hc : 0 ≤ C) : boxLower (K 1) := by
  obtain ⟨mark,⟨q,β,L,hq,hb,hl,s⟩,hg,hg',restart⟩ := canonical_facts sol
  have reg := fun μ hm => regular_from_smooth (s μ hm) (zero_lt_one.trans_le hq) hb hl
  exact box_lower zoom (reach_from_shapes zoom access) restart reg bands surv ha hr hc hg hg'

end Unified.Local18
