import CMPlaceBand

/-! The physical time-space-mark window has exactly the normalized
intensity after dilation and translation. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal Topology
namespace DotCM.Gate
open Classical
variable {a : Index}
open Unified Unified.Local16 G23.JointLaw
open Unified.Local17.Zoom.Jump
open DS5.Moments (markBox timeBox spaceBox)
variable {s h : ℝ≥0} {x c : ℝ}

theorem put_translation (a : Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    (actualBand a s hh x hc).carrier =
      Shift.translate s '' (actualBand a 0 hh x hc).carrier := by
  ext ⟨t,y,z⟩
  constructor
  · intro p
    have h0 : s ≤ t := (le_add_of_nonneg_right (by positivity : 0 ≤ h/4)).trans p.1.1
    refine ⟨(t-s,y,z),⟨?_,p.2⟩,Prod.ext (add_tsub_cancel_of_le h0) rfl⟩
    change t-s ∈ Icc (0+h/4) (0+h/2)
    rw [zero_add,zero_add]
    exact ⟨(le_tsub_iff_left h0).mpr p.1.1,tsub_le_iff_left.mpr p.1.2⟩
  · rintro ⟨⟨v,u,r⟩,p,e⟩
    change (s+v,u,r)=(t,y,z) at e
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right (fun e => Prod.mk.inj e)
    have p1 : v ∈ Icc (h/4) (h/2) := by simpa [calendar] using p.1
    exact ⟨⟨add_le_add_right p1.1 _,add_le_add_right p1.2 _⟩,p.2⟩

theorem put_law (a : Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    MeasurePreserving (put a s h x) (DS5.Box.law a (c-1))
      ((intensity a).restrict (actualBand a s hh x hc).carrier) := by
  let B := (actualBand a 0 hh x hc).carrier
  have mB : MeasurableSet B := (actualBand a 0 hh x hc).measurable
  have m0 : MeasurePreserving (put a 0 h x) (DS5.Box.law a (c-1))
      ((intensity a).restrict B) := by
    have t := put_zero a hh x
    refine ⟨t.measurable,?_⟩
    rw [DS5.Box.law,←put_origin a hh x hc,←Measure.restrict_map t.measurable mB,t.map_eq]
  have mt : MeasurePreserving (Shift.translate s) ((intensity a).restrict B)
      ((intensity a).restrict (actualBand a s hh x hc).carrier) := by
    have mt := Shift.translate_embed s
    refine ⟨mt.measurable,?_⟩
    ext U mU
    rw [Measure.map_apply mt.measurable mU,Measure.restrict_apply (mt.measurable mU),
      Measure.restrict_apply mU,put_translation,
      ← Shift.intensity_translate a s ((mt.measurable mU).inter mB),inter_comm _ B,
      image_inter_preimage,inter_comm]
  have e : put a s h x = Shift.translate s ∘ put a 0 h x := by
    funext p
    simp [Shift.translate,put]
  rw [e]
  exact mt.comp m0

theorem put_rate (a : Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    (intensity a).real (actualBand a s hh x hc).carrier = DS5.Box.rate a (c-1) := by
  rw [← DS5.Box.law_mass]
  have he := congrArg (fun μ => μ univ) (put_law a s hh x hc).map_eq
  rw [Measure.map_apply (put_meas _ _ _ _) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ] at he
  rw [measureReal_def,measureReal_def,he]

end DotCM.Gate
#check @DotCM.Gate.put_translation
#print axioms DotCM.Gate.put_translation
#check @DotCM.Gate.put_law
#print axioms DotCM.Gate.put_law
#check @DotCM.Gate.put_rate
#print axioms DotCM.Gate.put_rate
