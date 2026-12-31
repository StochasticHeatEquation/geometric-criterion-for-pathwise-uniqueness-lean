import R7Atom
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Zoom.Jump (markUnit rescale rescale_meas)

def scalePoint (a : Stable.Index) (s h : ℝ≥0) (x : ℝ) (p : Point) : Point :=
  rescale a h x (p.1-s,p.2)

theorem local_eval (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (ω : Ω) {A : Set Point} (hA : MeasurableSet A) :
    (Gate.localPRM N s hh x).N ω A = N.N ω (Shift.pushed s (rescale α h x ⁻¹' A)) := by
  change ((Shift.shiftedMeasure N s ω).map (rescale α h x)) A = _
  rw [Measure.map_apply (rescale_meas _ _ _) hA,
    Shift.shiftedMeasure_eval N s ω ((rescale_meas _ _ _) hA)]

theorem point_pushed (α : Stable.Index) (s h : ℝ≥0) (x : ℝ) {p : Point} (hp : s < p.1)
    {A : Set Point} :
    p ∈ Shift.pushed s (rescale α h x ⁻¹' A) ↔ scalePoint α s h x p ∈ A := by
  have he : Shift.translate s (p.1-s,p.2) = p := Prod.ext (add_tsub_cancel_of_le hp.le) rfl
  constructor
  · rintro ⟨q,hq,e⟩
    have h := (Shift.translate_embed s).injective (e.trans he.symm)
    subst q
    exact hq.1
  exact fun e => ⟨(p.1-s,p.2),⟨e,tsub_pos_of_lt hp⟩,he⟩

theorem local_edit (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (ω : Ω) {p : Point} (hp : Gate.first (Gate.actualBand α s hh x hc) p (N.N ω))
    (hl : Gate.rank α c (p.2.2 / markUnit α h) < 1/2) :
    (Gate.localPRM (driver α) s hh x).N (picked N s hh x hc ω) +
      Measure.dirac (scalePoint α s h x p) =
      (Gate.localPRM N s hh x).N ω + Measure.dirac (scalePoint α s h x (afterPoint α h c p)) := by
  have ht := (point_pos hp hl).1
  obtain ⟨_,_,e,j⟩ := Gate.physical_low s hh x hc hp hl
  have edit : Gate.physicalEdit α s hh x hc (N.N ω) + Measure.dirac p =
      N.N ω + Measure.dirac (afterPoint α h c p) := by
    rw [j]
    exact (add_right_comm _ _ _).trans (congrArg (· + Measure.dirac (afterPoint α h c p)) e.symm)
  ext A hA
  let U := Shift.pushed s (rescale α h x ⁻¹' A)
  have mu : MeasurableSet U := Shift.pushed_meas s ((rescale_meas _ _ _) hA)
  have eq := congrArg (fun ν : Measure Point => ν U) edit
  have ht' : s < (afterPoint α h c p).1 := ht
  rw [add_apply,add_apply,local_eval _ _ _ _ _ hA,local_eval _ _ _ _ _ hA,
    picked_in N s hh x hc ⟨p,hp,hl⟩,Measure.dirac_apply' _ hA,Measure.dirac_apply' _ hA]
  simp only [add_apply,Measure.dirac_apply' _ mu] at eq
  change Gate.physicalEdit α s hh x hc (N.N ω) U + _ = N.N ω U + _
  have hp₁ : p ∈ U ↔ scalePoint α s h x p ∈ A := point_pushed α s h x ht
  have hp₂ : afterPoint α h c p ∈ U ↔ scalePoint α s h x (afterPoint α h c p) ∈ A :=
    point_pushed α s h x ht'
  have em {p q : Point} (he : p ∈ U ↔ q ∈ A) :
      U.indicator (1 : Point → ℝ≥0∞) p = A.indicator 1 q := by
    by_cases hu : p ∈ U
    · rw [indicator_of_mem hu,indicator_of_mem (he.mp hu)]
      rfl
    · rw [indicator_of_notMem hu,indicator_of_notMem (mt he.mpr hu)]
  rw [← em hp₁,← em hp₂]
  exact eq

theorem local_unchanged (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (ω : Ω) (hz : N.N ω ∉ Gate.beforeLow α s hh x hc) :
    (Gate.localPRM (driver α) s hh x).N (picked N s hh x hc ω) = (Gate.localPRM N s hh x).N ω := by
  rw [picked_out N s hh x hc hz]
  rfl

def localEffect (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (g : Ω × Point → ℝ) (t : ℝ≥0) (ω : Ω) :=
  Gate.sample N s hh x hc
    (fun z => if (scalePoint α s h x z.2).1 ≤ t then
      g (z.1,scalePoint α s h x (afterPoint α h c z.2)) - g (z.1,scalePoint α s h x z.2) else 0) 0 ω

theorem local_replaced (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (g : Ω × Point → ℝ) :
    Replaced (Gate.localPRM N s hh x) (Gate.localPRM (driver α) s hh x)
      (picked N s hh x hc) g (localEffect N s hh x hc g) := by
  refine ae_of_all _ fun ω => ?_
  by_cases hz : N.N ω ∈ Gate.beforeLow α s hh x hc
  · obtain ⟨p,hp,hl⟩ := hz
    exact Or.inr ⟨scalePoint α s h x p,scalePoint α s h x (afterPoint α h c p),rfl,
      local_edit N s hh x hc ω hp hl,fun _ => Gate.sample_eq N s hh x hc _ 0 ω hp hl⟩
  · exact Or.inl ⟨local_unchanged N s hh x hc ω hz,fun _ => by simp [localEffect,Gate.sample,hz]⟩

end DotCM.Fields
#check @DotCM.Fields.local_eval
#print axioms DotCM.Fields.local_eval
#check @DotCM.Fields.point_pushed
#print axioms DotCM.Fields.point_pushed
#check @DotCM.Fields.local_edit
#print axioms DotCM.Fields.local_edit
#check @DotCM.Fields.local_unchanged
#print axioms DotCM.Fields.local_unchanged
#check @DotCM.Fields.local_replaced
#print axioms DotCM.Fields.local_replaced
