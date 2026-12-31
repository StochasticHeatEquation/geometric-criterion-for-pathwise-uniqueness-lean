import Unified.Local16.StrongScalar
import Unified.Theory15.MildAfterCutMain

/- Deterministic translation of the original B52 interval identity.
The cut remains on the initial-state side. All compensated marks are kept. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Move_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot SheTheorem Gaussian Stable
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped Unified.Conv
open Theory15
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {b : Fixed a} {r T : ℝ≥0} {μ : State} {u : Paths.Field Ω}
    {X : Paths.Process Ω} {d : Driver P F a}

def move (r : ℝ≥0) (G : Mild.Source) : Mild.Source where
  g p := G.g (p.1-r,p.2)
  cont := G.cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  supp := by
    obtain ⟨K,hK,h⟩ := exists_compact_iff_hasCompactSupport.mpr G.supp
    refine exists_compact_iff_hasCompactSupport.mp
      ⟨(fun z : ℝ × ℝ => (z.1+r,z.2)) '' K,
       hK.image ((continuous_fst.add continuous_const).prodMk continuous_snd),?_⟩
    intro z hz
    exact h _ (fun h' => hz ⟨(z.1-r,z.2),h',by simp⟩)

theorem move_integral (r s T : ℝ≥0) (f : ℝ → ℝ) :
    (∫ t in Ioc ((r+s:ℝ≥0):ℝ) ((r+T:ℝ≥0):ℝ), f t) =
      ∫ t in Ioc (s:ℝ) (T:ℝ), f (r+t) := by
  have h := (measurePreserving_add_left volume (r:ℝ)).setIntegral_preimage_emb
    (Homeomorph.addLeft (r:ℝ)).measurableEmbedding f (Ioc ((r+s:ℝ≥0):ℝ) ((r+T:ℝ≥0):ℝ))
  have ha : (fun t : ℝ => (r:ℝ)+t) ⁻¹' Ioc ((r+s:ℝ≥0):ℝ) ((r+T:ℝ≥0):ℝ) =
      Ioc (s:ℝ) (T:ℝ) := by ext; simp
  rw [ha] at h
  exact h.symm

theorem move_slice (r : ℝ≥0) (G : Mild.Source) (t : ℝ) :
    (move r G).slice (r+t) = G.slice t := by
  ext x
  change G.g ((r:ℝ)+t-r,x) = G.g (t,x)
  rw [add_sub_cancel_left]

theorem move_potential (G : Mild.Source) (r T s : ℝ≥0) (y : ℝ) :
    AfterCut.after r ((move r G).potential (r+T)) (r+s,y) = G.potential T (s,y) := by
  rcases eq_or_lt_of_le (show 0 ≤ s from zero_le) with h|h
  · subst s
    simp [AfterCut.after,Conv.potential_off G (T:=T) (s:=0) (by simp)]
  have hs : r < r+s := lt_add_of_pos_right _ h
  rw [AfterCut.after,indicator_of_mem (show (r+s,y) ∈ Prod.fst ⁻¹' Ioi r from hs),
    Mild.Source.potential_eq _ _ _ (lt_of_le_of_lt (show 0 ≤ r from zero_le) hs),G.potential_eq T s h,
    move_integral]
  simp only [move_slice,NNReal.coe_add,add_sub_add_left_eq_sub]

omit m in
theorem move_observe (G : Mild.Source) (r T : ℝ≥0) (u : Paths.Field Ω) (w : Ω) :
    (∫ s in Ioc (r:ℝ) ((r+T:ℝ≥0):ℝ), (move r G).observe u w s) =
      ∫ s in Ioc (0:ℝ) T, G.observe (fun t => u (r+t)) w s := by
  have he := move_integral r 0 T ((move r G).observe u w)
  rw [add_zero] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp [Mild.Source.observe,move,Real.toNNReal_add r.coe_nonneg hs.1.le]

theorem move_initial (G : Mild.Source) (r T : ℝ≥0) (ν : State) :
    inner ℝ (AfterCut.observe r (r+T) (move r G)) (AfterCut.start r (r+T) ν) =
      pair ν (G.start T) := by
  have he := move_integral r 0 T (fun t => pair ν (AfterCut.shifted r (move r G) t))
  rw [add_zero] at he
  rw [AfterCut.start_pair,he,← G.start_eq]
  simp only [AfterCut.shifted,move_slice,add_sub_cancel_left]
  rfl

theorem moved_pair (x : SchemePath d b.scheme γ μ X u) (r T : ℝ≥0)
    {M : ℝ≥0 → Ω → AfterCut.E r (r+T)}
    (j : AfterCut.Driven d r (r+T) (amplitude b.scheme γ u) M)
    (G : Mild.Source) :
    ∀ᵐ w ∂P, obsErr T G (X r) (fun t => u (r+t)) w =
      inner ℝ (AfterCut.observe r (r+T) (move r G)) (M (r+T) w) := by
  filter_upwards [AfterCut.driven_pair (path_equation x).1 j (move r G)] with w hw
  rw [move_observe,inner_add_right,move_initial] at hw
  exact sub_eq_iff_eq_add'.mpr hw

def movedSlab (r T : ℝ≥0) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (r:ℝ) ((r+T:ℝ≥0):ℝ))).prod volume

theorem move_slab (r T : ℝ≥0) :
    MeasurePreserving (fun z : ℝ × ℝ => ((r:ℝ)+z.1,z.2)) (Clock.spaceTime T) (movedSlab r T) ∧
    movedSlab r T ≤ Clock.spaceTime (r+T) := by
  have hp := (measurePreserving_add_left volume (r:ℝ)).restrict_preimage
      (measurableSet_Ioc (a:=(r:ℝ)) (b:=((r+T:ℝ≥0):ℝ)))
  have he : (fun s : ℝ => (r:ℝ)+s) ⁻¹' Ioc (r:ℝ) ((r+T:ℝ≥0):ℝ) = Ioc (0:ℝ) T := by
    ext; simp
  rw [he] at hp
  exact ⟨hp.prod (MeasurePreserving.id volume),
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_left r.coe_nonneg) le_rfl) le_rfl⟩

omit m in
theorem moved_field (r T : ℝ≥0) (u : Paths.Field Ω) (w : Ω) :
    realField (fun t => u (r+t)) w =ᵐ[Clock.spaceTime T]
      realField u w ∘ (fun z : ℝ × ℝ => ((r:ℝ)+z.1,z.2)) := by
  rw [Conv.spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with z hz
  simp [realField,Real.toNNReal_add r.coe_nonneg hz.1.le]

theorem moved_bounds (x : SchemePath d b.scheme γ μ X u) (r T : ℝ≥0) :
    (∫⁻ w, eLpNorm (realField (fun t => u (r+t)) w) 2 (Clock.spaceTime T) ∂P) ≠ ∞ ∧
    ∀ᵐ w ∂P, Integrable (Conv.field T (fun t => u (r+t)) w) volume := by
  obtain ⟨hp,hle⟩ := move_slab r T
  have hu := (path_equation x).2.1
  constructor
  · apply ne_top_of_le_ne_top ((window_of_path x).finite (r+T))
    apply lintegral_mono
    intro w
    change eLpNorm (realField (fun t => u (r+t)) w) 2 (Clock.spaceTime T) ≤
      eLpNorm (realField u w) 2 (Clock.spaceTime (r+T))
    rw [eLpNorm_congr_ae (moved_field r T u w),
      eLpNorm_comp_measurePreserving (realField_meas hu.predictable w).aestronglyMeasurable hp]
    exact eLpNorm_mono_measure _ hle
  · filter_upwards [Conv.RootPath.field_integrable hu] with w hw
    have h := hw (r+T)
    rw [Conv.field,integrable_indicator_iff (measurableSet_Ioc.preimage measurable_fst),
      IntegrableOn,← Conv.spaceTime_eq] at h ⊢
    change Integrable (realField u w) (Clock.spaceTime (r+T)) at h
    exact (hp.integrable_comp_of_integrable (h.mono_measure hle)).congr (moved_field r T u w).symm

end Unified.Local16.Strong

#check @Unified.Local16.Strong.move_integral
#print axioms Unified.Local16.Strong.move_integral
#check @Unified.Local16.Strong.move_slice
#print axioms Unified.Local16.Strong.move_slice
#check @Unified.Local16.Strong.move_potential
#print axioms Unified.Local16.Strong.move_potential
#check @Unified.Local16.Strong.move_observe
#print axioms Unified.Local16.Strong.move_observe
#check @Unified.Local16.Strong.move_initial
#print axioms Unified.Local16.Strong.move_initial
#check @Unified.Local16.Strong.moved_pair
#print axioms Unified.Local16.Strong.moved_pair
#check @Unified.Local16.Strong.move_slab
#print axioms Unified.Local16.Strong.move_slab
#check @Unified.Local16.Strong.moved_field
#print axioms Unified.Local16.Strong.moved_field
#check @Unified.Local16.Strong.moved_bounds
#print axioms Unified.Local16.Strong.moved_bounds
