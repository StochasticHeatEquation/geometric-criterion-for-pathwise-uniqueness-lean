import Unified.RenewPathsAdapted

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Paths
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}

/-- Shifted path data, with the fixed-time density clause stated separately. -/
structure RandomPaths (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ) (ξ : Ω → FiniteMeasure ℝ)
    (X : Process Ω) (u : Paths.Field Ω) : Prop where
  adapted : Adapted F X
  initial : ∀ᵐ ω ∂P, X 0 ω = ξ ω
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  gaussian : α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)
  predictable : PredictableField F.predictable u
  leftDensity : RepresentsLeft P X u

def Fixed (X : Process Ω) (P : Measure Ω) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∃ v : Ω → ℝ → ℝ≥0,
    (∀ x, Measurable fun ω => v ω x) ∧
      ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X t ω : Measure ℝ) = densityMeasure (v ω)

theorem RandomPaths.initial_measurable [F.IsComplete P] (h : RandomPaths P F α ξ X u) :
    Measurable[F 0] ξ := by
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (h.adapted 0 hA)
  filter_upwards [h.initial] with ω hω
  simp only [mem_preimage,hω]


theorem cadlag_shift {Y : ℝ≥0 → FiniteMeasure ℝ} (hy : IsCadlag Y) (r : ℝ≥0) :
    IsCadlag (fun s => Y (r+s)) := by
  constructor
  · intro t
    refine (hy.isRightContinuous (r+t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (show t < s from hs) r
  · intro t
    refine ⟨Y.leftLim (r+t), (hy.tendsto_nhdsLT_leftLim (r+t)).comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (show s < t from hs) r

theorem leftLim_shift {Y : ℝ≥0 → FiniteMeasure ℝ} (hy : IsCadlag Y) (r : ℝ≥0)
    {s : ℝ≥0} (hs : 0 < s) :
    Function.leftLim (fun t => Y (r+t)) s = Y.leftLim (r+s) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  refine tendsto_nhds_unique ((cadlag_shift hy r).tendsto_nhdsLT_leftLim s)
    ((hy.tendsto_nhdsLT_leftLim (r+s)).comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩))
  filter_upwards [self_mem_nhdsWithin] with t ht using add_lt_add_right (show t < s from ht) r

theorem time_translate [SFinite P] (hm : Measurable τ) :
    MeasurePreserving (fun z : Ω × ℝ => (z.1,(τ z.1 : ℝ) + z.2))
      (P.prod volume) (P.prod volume) := by
  apply (MeasurePreserving.id P).skew_product (g := fun ω s => (τ ω:ℝ)+s)
  · exact (hm.coe_nnreal_real.comp measurable_fst).add measurable_snd
  · exact ae_of_all _ fun ω => (measurePreserving_add_left volume (τ ω:ℝ)).map_eq


theorem represents_shift [SFinite P] (hm : Measurable τ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hu : RepresentsLeft P X u) :
    RepresentsLeft P (fun t ω => X (τ ω+t) ω) (fun t ω => u (τ ω+t) ω) := by
  have he : P.prod (volume.restrict (Ioi (0:ℝ))) =
      (P.prod volume).restrict (univ ×ˢ Ioi (0:ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  unfold RepresentsLeft at hu ⊢
  rw [he,ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)] at hu ⊢
  filter_upwards [(time_translate hm (P := P)).quasiMeasurePreserving.ae hu,
    Measure.quasiMeasurePreserving_fst.ae hc] with z h hz
  intro hs
  have hp : 0 < z.2 := hs.2
  have h' := h ⟨mem_univ _,show 0 < (τ z.1:ℝ)+z.2 from add_pos_of_nonneg_of_pos
    (τ z.1).val_nonneg hp⟩
  change FiniteMeasure.toMeasure (Function.leftLim (fun t => X t z.1) ((τ z.1:ℝ)+z.2).toNNReal) = densityMeasure (u ((τ z.1:ℝ)+z.2).toNNReal z.1) at h'
  simp only [Real.toNNReal_add (show 0 ≤ (τ z.1:ℝ) from (τ z.1).val_nonneg) hp.le,Real.toNNReal_coe] at h'
  rw [leftLim_shift hz (τ z.1) (Real.toNNReal_pos.mpr hp)]
  exact h'

theorem random_paths [SFinite P] [F.IsComplete P]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (h : PathData P F α μ X u) :
    RandomPaths P (filtration hτ) α (fun ω => X (τ ω) ω)
      (fun s ω => X (τ ω+s) ω) (fun s ω => u (τ ω+s) ω) := by
  have hm := (initial_measurable hτ).mono ((filtration hτ).le _) le_rfl
  refine ⟨fun s => read_stopping (stopping hτ s) h.adapted h.cadlag,
    ae_of_all _ (fun ω => by simp), ?_,?_,field hτ h.predictable,
      represents_shift hm h.cadlag h.leftDensity⟩
  · filter_upwards [h.cadlag] with ω hω using cadlag_shift hω (τ ω)
  · intro ha
    filter_upwards [h.gaussian ha] with ω hω using
      hω.comp (continuous_const.add continuous_id)

theorem Fixed.shift_countable (h : Fixed X P) (hm : Measurable τ)
    (hc : (range τ).Countable) : Fixed (fun s ω => X (τ ω+s) ω) P := by
  intro t ht
  let : Countable (range τ) := hc.to_subtype
  choose v hv ha using fun r : range τ => h (r.val+t) (add_pos_of_nonneg_of_pos bot_le ht)
  let R (ω : Ω) : range τ := ⟨τ ω,mem_range_self _⟩
  have hR : Measurable R := hm.subtype_mk
  refine ⟨fun ω => v (R ω) ω,fun x => ?_,?_⟩
  · intro A hA
    have he : (fun ω => v (R ω) ω x) ⁻¹' A =
        ⋃ r : range τ, (R ⁻¹' {r}) ∩ ((fun ω => v r ω x) ⁻¹' A) := by
      ext ω
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
      exact ⟨fun h => ⟨R ω,rfl,h⟩,fun ⟨r,hr,h⟩ => by rw [hr]; exact h⟩
    rw [he]
    exact MeasurableSet.iUnion fun r => (hR (measurableSet_singleton _)).inter (hv r x hA)
  · filter_upwards [ae_all_iff.mpr ha] with ω hω using hω (R ω)

theorem countable_fixed (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hc : (range τ).Countable) (h : PathData P F α μ X u) :
    Fixed (fun s ω => X (τ ω+s) ω) P :=
  Fixed.shift_countable h.fixed ((initial_measurable hτ).mono ((filtration hτ).le _) le_rfl) hc

end Unified.Shift
