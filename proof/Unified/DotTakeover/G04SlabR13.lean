import Unified.DotTakeover.G04TransportR12
open MeasureTheory Set Filter Unified SheTheorem Unified.Local16
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.ArcTest

abbrev Profile := ℝ≥0 → ℝ → ℝ≥0
abbrev slab (r s : ℝ≥0) := Ioc (r:ℝ) (s:ℝ) ×ˢ (univ : Set ℝ)
def fuel (α : ℝ) (u : Profile) :=
  (volume.prod volume).withDensity (fun p : ℝ × ℝ =>
    ENNReal.ofReal ((u p.1.toNNReal p.2 : ℝ)^α))
def move (r : ℝ≥0) := Prod.map (fun s : ℝ => r+s) (id : ℝ → ℝ)
def Segment (W : Iterate.Family) (μ : Iterate.Space) (u : Profile) (r s : ℝ≥0) :=
  ∀ t ∈ Ioc r s, ∀ y : ℝ, u t y = (W μ ((t:ℝ)-r) y).toNNReal

variable {c α : ℝ} {μ : Iterate.Space} {W : Iterate.Family}
    {A : Set ℝ} {r s T R : ℝ≥0} {u : Profile}

theorem slab_meas (r s : ℝ≥0) : MeasurableSet (slab r s) :=
  measurableSet_Ioc.prod MeasurableSet.univ

theorem slab_split (hrs : r ≤ s) (hs : s ≤ R) :
    slab r R = slab r s ∪ slab s R := by
  unfold slab
  rw [← union_prod, Ioc_union_Ioc_eq_Ioc (show (r:ℝ) ≤ s from hrs) (show (s:ℝ) ≤ R from hs)]

theorem shift_eq (r s : ℝ≥0) :
    MeasurePreserving (move r) (strip ((s:ℝ)-r)) ((volume.prod volume).restrict (slab r s)) := by
  have he : (fun x : ℝ => (r:ℝ)+x) ⁻¹' Ioc (r:ℝ) (s:ℝ) = Ioc (0:ℝ) (s-r) := by
    ext x
    simp only [mem_preimage,mem_Ioc,lt_add_iff_pos_right,le_sub_iff_add_le']
  have hv := (measurePreserving_add_left volume (r:ℝ)).restrict_preimage
    (measurableSet_Ioc (a:=(r:ℝ)) (b:=(s:ℝ)))
  rw [he] at hv
  rw [slab, ← Measure.restrict_prod_eq_prod_univ]
  exact hv.prod (MeasurePreserving.id _)

theorem embed (r : ℝ≥0) : MeasurableEmbedding (move r) :=
  (Homeomorph.addLeft (r:ℝ)).measurableEmbedding.prodMap MeasurableEmbedding.id

theorem shifted (hw : GlobalLaw α c W) (h : Segment W μ u r s) :
    (fuel α u).restrict (slab r s) =
      Measure.map (move r) ((strip ((s:ℝ)-r)).withDensity
        (fun p => ENNReal.ofReal (W μ p.1 p.2 ^ α))) := by
  rw [fuel,restrict_withDensity (slab_meas _ _),← (shift_eq r s).map_eq]
  ext B hB
  rw [withDensity_apply _ hB,Measure.map_apply (embed r).measurable hB,
    withDensity_apply _ ((embed r).measurable hB),MeasurableEmbedding.restrict_map (embed r),
    (embed r).lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (strip_pos ((s:ℝ)-r))] with p hp
  have ht : (r:ℝ) < (r:ℝ)+p.1 := lt_add_of_pos_right _ hp.1
  have hh : ((r:ℝ)+p.1).toNNReal ∈ Ioc r s :=
    ⟨NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ (r.coe_nonneg.trans ht.le)]; exact ht),
      Real.toNNReal_le_iff_le_coe.mpr (le_sub_iff_add_le'.mp hp.2.le)⟩
  have hq := hw.law μ ((s:ℝ)-r) (hp.1.trans hp.2)
  simp only [move,Prod.map, id_eq,h _ hh,Real.coe_toNNReal _ (r.coe_nonneg.trans ht.le),
    add_sub_cancel_left, Real.coe_toNNReal _ (hq.cone.range p.1 ⟨hp.1,hp.2.le⟩ p.2).1]

theorem fuel_fin (hw : GlobalLaw α c W) (h : Segment W μ u r s) :
    fuel α u (slab r s) < ∞ := by
  by_cases hst : r < s
  · have hi : Integrable (fun p : ℝ × ℝ => W μ p.1 p.2 ^ α) (strip ((s:ℝ)-r)) :=
      (hw.law μ _ (sub_pos.mpr (show (r:ℝ) < s from hst))).power
    rw [← Measure.restrict_apply_univ,shifted hw h,Measure.map_apply (embed r).measurable
      MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono (fun _ => Real.ofReal_le_eNorm _)) hi.2
  simp [slab,Ioc_eq_empty_of_le (show (s:ℝ) ≤ r from le_of_not_gt hst)]

theorem slab_integral (hw : GlobalLaw α c W) (h : Segment W μ u r s) (g : ℝ × ℝ → ℝ) :
    (∫ p in slab r s, g p ∂fuel α u) =
      ∫ p, g (r+p.1,p.2) * W μ p.1 p.2 ^ α ∂strip ((s:ℝ)-r) := by
  rw [shifted hw h,(embed r).integral_map]
  by_cases hrs : r < s
  · have q := hw.law μ ((s:ℝ)-r) (sub_pos.mpr (show (r:ℝ) < s from hrs))
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (W μ p.1 p.2 ^ α)) from
        (q.cone.meas.pow_const α).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [strip_pos ((s:ℝ)-r)] with p hp
    rw [smul_eq_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (q.cone.range _ ⟨hp.1,hp.2.le⟩ _).1 _)]
    exact mul_comm _ _
  simp [strip,Ioc_eq_empty_of_le (sub_nonpos.mpr (show (s:ℝ) ≤ r from le_of_not_gt hrs))]

theorem mass_shift (hw : GlobalLaw α c W) (h : Segment W μ u r s) (hrs : r ≤ s) :
    mass (flow W μ (s-r)) = mass μ - c * (fuel α u).real (slab r s) := by
  have e := slab_integral hw h (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at e
  rw [flow_mass hw, NNReal.coe_sub hrs,e]

theorem heat_shift (hw : GlobalLaw α c W) (h : Segment W μ u r s)
    (hrs : r ≤ s) (hs : s ≤ T) (hA : MeasurableSet A) :
    (heat (flow W μ (s-r)) (T-s)).real A =
      (heat μ (T-r)).real A - c * ∫ p in slab r s, probe T A 0 p.1 p.2 ∂fuel α u := by
  rw [transport hw μ hA hrs hs,slab_integral hw h]

variable {Ω : Type*} {v : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0}

theorem occ_fuel (α : ℝ) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    occ α v σ T ω = (fuel α (fun t => v t ω)).restrict (slab 0 (endTime T σ ω)) := by
  rw [fuel,restrict_withDensity (slab_meas _ _),slab,NNReal.coe_zero]
  rfl

theorem fuel_eq (ha : 0 ≤ α) (v : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :
    fuel α (fun t => v t ω) (slab 0 T) = ClockRoot.accrued α v ω T := by
  have e := occ_eq (v:=v) (T:=T) (σ:=fun _ => ⊤) ha ω
  rw [occ_fuel,Measure.restrict_apply_univ,
    show endTime T (fun _ => ⊤) ω = T by simp [endTime]] at e
  exact e

theorem marg_eq (u : Profile) (α : ℝ) (hs : s ≤ R) :
    (marginal ((fuel α u).restrict (slab 0 R))).real (Ioc (r:ℝ) (s:ℝ)) =
      (fuel α u).real (slab r s) := by
  rw [marginal,Measure.real_def,Measure.map_apply measurable_fst measurableSet_Ioc,
    Measure.restrict_apply (measurable_fst measurableSet_Ioc), inter_eq_left.mpr]
  · rw [show (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioc (r:ℝ) (s:ℝ) = slab r s by ext p; simp [slab]]
    rfl
  intro p hp
  change p.1 ∈ Ioc (r:ℝ) (s:ℝ) at hp
  exact ⟨⟨lt_of_le_of_lt (show ((0:ℝ≥0):ℝ) ≤ r from r.coe_nonneg) hp.1,hp.2.trans hs⟩,trivial⟩

end G04.Dual.ArcTest
