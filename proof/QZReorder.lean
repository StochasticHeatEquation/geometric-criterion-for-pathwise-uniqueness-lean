import QZR9Window
import TQZPower

/-! Relate the R12 box to the original tensor axes. Both changes of order
are measure preserving. Cutoffs account for the different endpoints. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal
namespace Unified.QuantZoom
open Gen.Par (PathData clockVol)
open Gen.Par.Physical
set_option maxHeartbeats 460000
set_option maxRecDepth 7500
variable {Ω : Type} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : ℝ}

/-- (h,(t,x)),ω is sent to (t,ω),(x,h). -/
def toBox : Axes × Ω ≃ᵐ Point Ω where
  toFun z := ((z.1.2.1,z.2),(z.1.2.2,z.1.1))
  invFun z := ((z.2.2,z.1.1,z.2.1),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun z : Axes × Ω => ((z.1.2.1,z.2),(z.1.2.2,z.1.1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Point Ω => ((z.2.2,z.1.1,z.2.1),z.1.2))
    fun_prop

def expanded (Q : Measure Ω) (a : ℝ) :=
  ((cut a 2).prod ((clockVol 4).prod (space 1))).prod Q

theorem to_box_preserving (Q : Measure Ω) [IsProbabilityMeasure Q] (a : ℝ) :
    MeasurePreserving toBox (expanded Q a) (boxVol Q 4 1 a 2) := by
  let s := cut a 2
  let t := clockVol 4
  let x := space 1
  have p := (measurePreserving_prodAssoc (t.prod x) s Q).comp
    ((Measure.measurePreserving_swap (μ:=s) (ν:=t.prod x)).prod (MeasurePreserving.id Q))
  have q := (measurePreserving_prodAssoc t x (s.prod Q)).comp p
  have u := (Measure.measurePreserving_swap (μ:=x.prod s) (ν:=Q)).comp
    ((measurePreserving_prodAssoc x s Q).symm _)
  exact ((measurePreserving_prodAssoc t Q (x.prod s)).symm _).comp
    (((MeasurePreserving.id t).prod u).comp q)

private def baseProduct (Q : Measure Ω) : Measure (Axes × Ω) :=
  ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (space 1))).prod Q

private def frame (J U : Set ℝ) : Set (Axes × Ω) :=
  (J ×ˢ (U ×ˢ univ)) ×ˢ univ

private theorem restrict_frame (Q : Measure Ω) [IsProbabilityMeasure Q] (J U : Set ℝ) :
    (baseProduct Q).restrict (frame J U) =
      ((volume.restrict J).prod ((volume.restrict U).prod (space 1))).prod Q := by
  rw [baseProduct,frame,← Measure.prod_restrict,← Measure.prod_restrict,
      ← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_univ]

theorem extend_axes (ha : 0 < a) (f : Axes × Ω → ℝ)
    (nz : ∀ z, f z ≠ 0 → z.1.1 ∈ Icc a 2 ∧ z.1.2.1 ∈ Icc (1:ℝ) 3) :
    (∫ z, f z ∂axes.prod Q) = ∫ z, f z ∂expanded Q a := by
  have lower : Ioc (-1:ℝ) 1 =ᵐ[volume] Icc (-1:ℝ) 1 := Ioc_ae_eq_Icc
  have scale : Ioc a 2 =ᵐ[volume] Icc a 2 := Ioc_ae_eq_Icc
  have first : axes.prod Q =
      (baseProduct Q).restrict (frame (Ioc 0 2) (Icc 1 3)) := by
    rw [restrict_frame,axes,scales,spatial,region,Measure.volume_eq_prod,
      ← Measure.prod_restrict,space,cut,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Measure.restrict_congr_set lower]
  have second : expanded Q a =
      (baseProduct Q).restrict (frame (Icc a 2) (Ioc 0 4)) := by
    rw [restrict_frame,expanded,cut,clockVol,Measure.restrict_congr_set
      scale]
  rw [first,second]
  have full (S : Set (Axes × Ω)) (h : ∀ z, f z ≠ 0 → z ∈ S) :
      (∫ z in S, f z ∂baseProduct Q) = ∫ z, f z ∂baseProduct Q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      Classical.byContradiction fun ne => hz (h z ne)
  refine (full _ ?_).trans ?_
  · intro z ne
    obtain ⟨hs,ht⟩ := nz z ne
    exact ⟨⟨⟨ha.trans_le hs.1,hs.2⟩,⟨ht,trivial⟩⟩,trivial⟩
  · symm
    apply full
    intro z ne
    obtain ⟨hs,ht⟩ := nz z ne
    exact ⟨⟨hs,⟨⟨zero_lt_one.trans_le ht.1,ht.2.trans (by norm_num)⟩,trivial⟩⟩,trivial⟩

theorem off_time {t x : ℝ} (outside : t ∉ Icc (1:ℝ) 3) :
    χ (t,x) = 0 ∧ χs (t,x) = 0 ∧ χxx (t,x) = 0 := by
  have z (s : ℝ) (hs : s ∉ Icc (1:ℝ) 3) : bump (s-2) = 0 := by
    unfold bump
    apply Real.smoothTransition.zero_of_nonpos
    simp only [mem_Icc,not_and_or,not_le] at hs
    rcases hs with left|right
    · nlinarith [sq_nonneg (s-1)]
    · nlinarith [sq_nonneg (s-3)]
  have eq : (fun r => χ (r,x)) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds outside] with r hr
    simp [χ,z r hr]
  refine ⟨by simp [χ,z _ outside],?_,by simp [χxx,z _ outside]⟩
  rw [← (chi_derivatives t x).1,eq.deriv_eq]
  simp

end Unified.QuantZoom
