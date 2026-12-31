import R4Fields
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Classical DotCMCompact.SignedMild
variable {A : Set Ω}

theorem path_left (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (pu : Paths.PredictableField F.predictable u)
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P Y v)
    (ho : ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure) :
    ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) 1)),
      FiniteMeasure.toMeasure (Function.leftLim (fun t => selected A X Y t p.1) p.2.toNNReal) =
        Paths.densityMeasure (field A u v p.2.toNNReal p.1) ∧
      (p.1 ∈ A → u p.2.toNNReal p.1 ≤ᵐ[volume] v p.2.toNNReal p.1) := by
  have hsub : P.prod (volume.restrict (Ioc (0:ℝ) 1)) ≤ P.prod (volume.restrict (Ioi (0:ℝ))) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set _ Ioc_subset_Ioi_self)
  filter_upwards [ae_mono hsub hu,ae_mono hsub hv,
    Measure.quasiMeasurePreserving_fst.ae hx,Measure.quasiMeasurePreserving_fst.ae hy,
    Measure.quasiMeasurePreserving_fst.ae ho,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)))]
    with p h1 h2 hc hd he ht
  by_cases hw : p.1 ∈ A
  · have hk := excess_left hc hd (he hw) (Real.toNNReal_pos.mpr ht.1)
    have hm := pred_section pu p.2.toNNReal p.1
    have hq := excess_density hm h1 h2 hk.2
    refine ⟨?_,fun _ => densities_le hm h1 h2 hk.2⟩
    have ee : field A u v p.2.toNNReal p.1 =
        (fun y => v p.2.toNNReal p.1 y - u p.2.toNNReal p.1 y) := by
      funext y
      simp [field,diff,hw]
    rw [ee]
    simp only [selected,ite_eq_left hw,hk.1]
    exact hq
  refine ⟨?_,fun h => (hw h).elim⟩
  have hz : Function.leftLim (fun _ : ℝ≥0 => (0 : State)) p.2.toNNReal = 0 :=
    continuousWithinAt_const.leftLim_eq
  simp [selected,field,hw,hz,Paths.densityMeasure]

theorem selected_cad (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (ho : ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => selected A X Y t ω) := by
  filter_upwards [hx,hy,ho] with ω h1 h2 h
  by_cases ha : ω ∈ A
  · simpa only [selected,ite_eq_left ha] using excess_cad h1 h2 (h ha)
  simp only [selected,ite_eq_right ha]
  exact continuous_const.isCadlag

theorem spatial (b : Strong.Fixed a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hA : MeasurableSet[F 0] A)
    (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (pu : Paths.PredictableField F.predictable u) (pv : Paths.PredictableField F.predictable v)
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P Y v)
    (ho : ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure)
    (h2 : ∀ᵐ ω ∂P, MemLp (realD (realField v) ω) 2 (slab 0 1)) :
    SpatialData P F γ (selected A X Y) (field A u v) (coeff A b γ u v) := by
  have hl := path_left hx hy pu hu hv ho
  refine ⟨selected_cad hx hy ho,field_pred hA pu pv,hl.mono (fun _ h => h.1),?_,
    coeff_pred b γ hA pu pv,h2.mono (fun _ h => field_square hA pu pv h)⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hl] with ω hω
  filter_upwards [hω] with t ht
  by_cases h : ω ∈ A
  · filter_upwards [ht.2 h] with y hy'
    simp only [coeff,Tail.mask,field,indicator_of_mem h,diff]
    exact slope_bound b hg hg' hy'
  filter_upwards with y
  simp only [coeff,Tail.mask,indicator_of_notMem h,abs_zero]
  exact Real.rpow_nonneg (NNReal.coe_nonneg _) _

end DotCM.Fields
#check @DotCM.Fields.path_left
#print axioms DotCM.Fields.path_left
#check @DotCM.Fields.selected_cad
#print axioms DotCM.Fields.selected_cad
#check @DotCM.Fields.spatial
#print axioms DotCM.Fields.spatial
