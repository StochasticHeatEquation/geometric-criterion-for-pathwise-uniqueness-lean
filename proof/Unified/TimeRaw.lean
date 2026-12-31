import Unified.MildShiftPRM
import Unified.MildRestart

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable

variable {Ω : Type*}

def shifted (τ : Ω → ℝ≥0) (g : Ω × Point → ℝ) (z : Ω × Point) :=
  g (z.1,translate (τ z.1) z.2)


theorem map_shift (M : Measure Point) (r t : ℝ≥0) :
    Measure.map (translate r) (((M.comap (translate r)).restrict {p : Point | 0 < p.1}).restrict
      {p : Point | p.1 ≤ t}) = M.restrict {p : Point | r < p.1 ∧ p.1 ≤ r+t} := by
  have him : translate r '' ({p : Point | p.1 ≤ t} ∩ {p : Point | 0 < p.1}) =
      {p : Point | r < p.1 ∧ p.1 ≤ r+t} := by
    ext p
    constructor
    · rintro ⟨q,⟨hq,hq'⟩,rfl⟩
      exact ⟨lt_add_of_pos_right _ hq', add_le_add_right hq _⟩
    · rintro ⟨hp,hp'⟩
      refine ⟨(p.1-r,p.2),⟨show p.1-r ≤ t from tsub_le_iff_right.mpr ?_,show 0 < p.1-r from tsub_pos_of_lt hp⟩,?_⟩
      · exact hp'.trans_eq (add_comm r t)
      · simp [translate,add_tsub_cancel_of_le hp.le]
  have hr := (translate_embed r).measurableSet_range
  rw [Measure.restrict_restrict (measurableSet_le measurable_fst measurable_const),
    (translate_embed r).restrict_comap, (translate_embed r).map_comap,
    Measure.restrict_restrict hr, inter_eq_self_of_subset_right (image_subset_range _ _), him]

theorem integral_shift (M : Measure Point) (r t : ℝ≥0) (f : Point → ℝ) :
    (∫ p in {p : Point | p.1 ≤ t}, f (translate r p)
      ∂(M.comap (translate r)).restrict {p : Point | 0 < p.1}) =
    ∫ p in {p : Point | p.1 ≤ r+t}, {q : Point | r < q.1}.indicator f p ∂M := by
  have hm : MeasurableSet {q : Point | r < q.1} := measurableSet_lt measurable_const measurable_fst
  rw [← (translate_embed r).integral_map f,map_shift,integral_indicator hm,
    Measure.restrict_restrict hm]
  rfl

theorem comap_translate (a : Index) (s : ℝ≥0) :
    (intensity a).comap (translate s) = intensity a := by
  ext A hA
  rw [(translate_embed s).comap_apply,intensity_translate a s hA]

theorem intensity_shift (a : Index) (r : ℝ≥0) :
    ((intensity a).comap (translate r)).restrict {p : Point | 0 < p.1} = intensity a := by
  ext A hA
  rw [Measure.restrict_apply hA,(translate_embed r).comap_apply]
  exact pushed_intensity a r hA

variable [m : MeasurableSpace Ω] {F F' : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F} {E : MarkedPRM a P F'}
    {τ : Ω → ℝ≥0} {g : Ω × Point → ℝ}

theorem value_shift_raw (hn : ∀ ω, E.N ω = shiftedMeasure D (τ ω) ω) (g : Ω × Point → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    E.value (shifted τ g) t ω = D.value ((later τ).indicator g) (τ ω + t) ω := by
  have he : (fun p => (later τ).indicator g (ω,p)) =
      {q : Point | τ ω < q.1}.indicator (fun p => g (ω,p)) := by
    ext p
    by_cases h : τ ω < p.1 <;> simp [later,indicator,h]
  have hi := integral_shift (intensity a) (τ ω) t (fun p => g (ω,p))
  rw [intensity_shift] at hi
  unfold MarkedPRM.value raw shifted
  rw [hn,shiftedMeasure,integral_shift (D.N ω) (τ ω) t (fun p => g (ω,p)),hi,he]

theorem value_shift (hn : ∀ ω, E.N ω = shiftedMeasure D (τ ω) ω) (h : SimpleWindow a F g) :
    ∀ᵐ ω ∂P, ∀ t, E.value (shifted τ g) t ω =
      D.value g (τ ω + t) ω - D.value g (τ ω) ω := by
  filter_upwards [D.value_after_stop h τ] with ω hw t
  rw [value_shift_raw hn,hw,min_eq_left (le_add_of_nonneg_right (show 0 ≤ t from bot_le))]

end Unified.Shift
