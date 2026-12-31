import R4Zoom
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader DotCMCompact.SignedMild
variable {h : ℝ≥0}

theorem slab_shift (r : ℝ≥0) :
    MeasurePreserving (fun z : ℝ × ℝ => ((r:ℝ)+z.1,z.2)) (slab 0 1) (slab r (r+1)) := by
  have h := (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) ((r:ℝ),0)).restrict_preimage
    (show MeasurableSet (Theory15.AfterCut.region r (r+1)) from measurableSet_Ioo.prod MeasurableSet.univ)
  have e : (fun z : ℝ × ℝ => ((r:ℝ),0) + z) ⁻¹' Theory15.AfterCut.region r (r+1) = Theory15.AfterCut.region 0 1 := by
    ext z
    simp [Theory15.AfterCut.region,mem_Ioo]
  rw [e] at h
  simpa only [Prod.mk_add_mk,Prod.add_def,zero_add] using h

def cut (s : ℝ≥0) (z : Ω → Strong.Cad) : Paths.Process Ω :=
  Strong.track (Strong.tail s ∘ z)

def read (s h : ℝ≥0) (k x : ℝ) (z : Ω → Strong.Cad) : Paths.Field Ω :=
  Zoom.field h k x (leftDensity (cut s z))

def view (s h : ℝ≥0) (k x : ℝ) (z : Ω → Strong.Cad) : Paths.Process Ω :=
  Zoom.process h k x (cut s z)

omit m in
theorem cut_square (hh : 0 < h) (s : ℝ≥0) (k x : ℝ) (z : Ω → Strong.Cad) (ω : Ω)
    (h2 : MemLp (ClockRoot.realField (Zoom.field h k x (leftDensity (Strong.track z))) ω)
      2 (slab (s/h) (s/h+1))) :
    MemLp (realD (realField (read s h k x z)) ω) 2 (slab 0 1) := by
  apply (h2.comp_measurePreserving (slab_shift (s/h))).ae_eq
  filter_upwards [ae_restrict_mem
      (show MeasurableSet (Theory15.AfterCut.region 0 1) from measurableSet_Ioo.prod MeasurableSet.univ)]
    with p hp
  have ht : 0 < p.1 := by simpa using hp.1.1
  have e : h * ((↑(s/h) : ℝ) + p.1).toNNReal = s + h * p.1.toNNReal := by
    rw [Real.toNNReal_add (NNReal.coe_nonneg _) ht.le,Real.toNNReal_coe,mul_add,
      mul_div_cancel₀ _ hh.ne']
  change (↑(((h:ℝ)^(-k)).toNNReal * fromPath (h * ((↑(s/h) : ℝ) + p.1).toNNReal)
    (z ω).val (x + Real.sqrt h * p.2)) : ℝ) =
      ↑(((h:ℝ)^(-k)).toNNReal * fromPath (h * p.1.toNNReal)
        (Strong.tail s (z ω)).val (x + Real.sqrt h * p.2))
  rw [e,Gate.left_at_cut (z ω) s (mul_pos hh (Real.toNNReal_pos.mpr ht))]

end DotCM.Fields
#check @DotCM.Fields.slab_shift
#print axioms DotCM.Fields.slab_shift
#check @DotCM.Fields.cut_square
#print axioms DotCM.Fields.cut_square
