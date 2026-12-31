import R7Effect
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

open Zoom.Jump (markUnit mark_unit_pos)

theorem point_pos {ν : Measure Point} {p : Point}
    (hp : Gate.first (Gate.actualBand α s hh x hc) p ν)
    (hl : Gate.rank α c (p.2.2 / markUnit α h) < 1/2) :
    s < p.1 ∧ 0 < p.1 ∧ 0 < p.2.2 ∧ 0 < (afterPoint α h c p).2.2 := by
  have h₀ : s < p.1 := (lt_add_of_pos_right s (show 0 < h/4 by positivity)).trans_le hp.2.1.1.1
  have hp' : p.2.2 / markUnit α h ∈ Icc 1 c := hp.2.1.2.2
  have m := mark_unit_pos α hh
  have hj := (Gate.physical_low s hh x hc hp hl).2.1.1
  exact ⟨h₀,(bot_le : 0 ≤ s).trans_lt h₀,
    by simpa only [zero_mul] using (lt_div_iff₀ m).mp (zero_lt_one.trans_le hp'.1),
    mul_pos m (zero_lt_one.trans_le hj)⟩

def atomWeight (α : Stable.Index) (h : ℝ≥0) (c : ℝ) (u : Paths.Field Ω)
    (ω : Ω) (p : Point) : ℝ :=
  (u p.1 ω p.2.1 : ℝ) * ((afterPoint α h c p).2.2 - p.2.2)

def atomJump (α : Stable.Index) (h : ℝ≥0) (c : ℝ) (u : Paths.Field Ω)
    (ω : Ω) (p : Point) (t : ℝ≥0) : Conv.Space :=
  if p.1 ≤ t then atomWeight α h c u ω p • Conv.atom t p.1 p.2.1 else 0

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem effect_atom (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (u : Paths.Field Ω) (t : ℝ≥0) (y : Conv.Space) (ω : Ω) {p : Point}
    (hp : Gate.first (Gate.actualBand α s hh x hc) p (N.N ω))
    (hl : Gate.rank α c (p.2.2 / markUnit α h) < 1/2) :
    editEffect N s hh x hc
      (markedSlice (fun ω d z => ⟪y,Conv.integrand t 1 u d ω z⟫_ℝ) 0 t univ) t ω =
      ⟪y,atomJump α h c u ω p t⟫_ℝ := by
  rw [effect_value N s hh x hc _ ω hp hl t]
  obtain ⟨_,ht,ho,hn⟩ := point_pos hp hl
  by_cases hpt : p.1 ≤ t
  · have hm : p ∈ (univ ∩ (Prod.fst ⁻¹' Ioc (0:ℝ≥0) t) : Set Point) := ⟨mem_univ _,ht,hpt⟩
    have hm' : afterPoint α h c p ∈ (univ ∩ (Prod.fst ⁻¹' Ioc (0:ℝ≥0) t) : Set Point) :=
      ⟨mem_univ _,ht,hpt⟩
    simp only [ite_eq_left hpt,markedSlice,indicator_of_mem hm',indicator_of_mem hm,
      max_eq_left ho.le,max_eq_left hn.le,atomJump,atomWeight,Conv.integrand,Real.rpow_one,
      real_inner_smul_right]
    unfold afterPoint
    dsimp only
    ring
  · simp [atomJump,hpt]

end DotCM.Fields
#check @DotCM.Fields.point_pos
#print axioms DotCM.Fields.point_pos
#check @DotCM.Fields.effect_atom
#print axioms DotCM.Fields.effect_atom
