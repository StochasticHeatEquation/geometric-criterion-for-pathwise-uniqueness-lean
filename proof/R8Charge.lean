import R8Normal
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

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open Zoom.Jump (markUnit mark_unit_pos)


omit [F.IsComplete P] [F.IsRightContinuous] in
theorem charge_test (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) {f : Ω × Point → ℝ}
    (mf : Measurable f) (ξ γ : ℝ) (g : Test) (ω : Ω) :
    sourceTest (finiteVersion (Gate.charge N s hh x hc ξ γ mf)) g ω =
      (ENNReal.ofReal (Gate.changedMass α c ξ γ
        (Gate.sample N s hh x hc f 0) (Gate.markAt N s hh x hc) ω)).toReal *
        g (Gate.sourcePlace N s hh x hc ω) := by
  have hf : Gate.charge N s hh x hc ξ γ mf ω univ < ∞ := by
    simp [Gate.charge,ENNReal.ofReal_lt_top]
  have he : (finiteVersion (Gate.charge N s hh x hc ξ γ mf) ω).toMeasure =
      Gate.charge N s hh x hc ξ γ mf ω := by
    have hx : finiteVersion (Gate.charge N s hh x hc ξ γ mf) ω =
        ⟨Gate.charge N s hh x hc ξ γ mf ω,⟨hf⟩⟩ := dite_eq_left hf
    rw [hx]
    rfl
  rw [sourceTest,he]
  change (∫ z, g z ∂(ENNReal.ofReal (Gate.changedMass α c ξ γ
    (Gate.sample N s hh x hc f 0) (Gate.markAt N s hh x hc) ω) •
      Measure.dirac (Gate.sourcePlace N s hh x hc ω))) = _
  rw [integral_smul_measure,integral_dirac,smul_eq_mul]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem charge_identity (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {g : Ω × Point → ℝ} (mg : Measurable g) (b : Strong.Fixed α.val)
    (hγ : 0 ≤ γ) (v : Paths.Field Ω) (ω : Ω) (t : ℝ≥0) (f : ℝ → ℝ)
    (ha : ∀ p, Gate.first (Gate.actualBand α s hh x hc) p (N.N ω) →
      Gate.rank α c (p.2.2 / markUnit α h) < 1/2 →
      let q := scalePoint α s h x p
      q.2.1 ∈ b.A ∧ g (ω,p) = (v q.1 ω q.2.1 : ℝ)) :
    let G := testMark b γ f v
    localEffect N s hh x hc G t ω - localEffect N s hh x hc G 0 ω =
      sourceTest (finiteVersion (Gate.charge N s hh x hc b.ξ γ mg)) (block 0 t f) ω := by
  classical
  intro G
  rw [charge_test]
  by_cases hn : N.N ω ∈ Gate.beforeLow α s hh x hc
  · obtain ⟨p,hp,hl⟩ := hn
    let q := scalePoint α s h x p
    let m := (scalePoint α s h x (afterPoint α h c p)).2.2
    obtain ⟨e,_,ht,hz,hm,hu⟩ := normalized_point N s hh x hc ω hp hl
    obtain ⟨hy,eg⟩ := ha p hp hl
    have h0 : 0 ≤ Gate.active b.ξ γ (v q.1 ω q.2.1) :=
      sub_nonneg.mpr (Real.rpow_le_rpow b.pos.le
        (le_add_of_nonneg_left (NNReal.coe_nonneg _)) hγ)
    have eh : (amplitude b.scheme γ v q.1 ω q.2.1 : ℝ) =
        Gate.active b.ξ γ (v q.1 ω q.2.1) := by
      change (↑(if q.2.1 ∈ b.A then (Gate.active b.ξ γ (v q.1 ω q.2.1)).toNNReal else 0) : ℝ) = _
      rw [ite_eq_left hy,Real.coe_toNNReal _ h0]
    have hm' : 0 < m := hz.trans hm
    have eval (d : ℝ≥0) : localEffect N s hh x hc G d ω =
        if q.1 ≤ d then f q.2.1 * Gate.active b.ξ γ (v q.1 ω q.2.1) * (m - q.2.2) else 0 := by
      rw [localEffect,Gate.sample_eq N s hh x hc _ _ ω hp hl]
      change (if q.1 ≤ d then f q.2.1 * (amplitude b.scheme γ v q.1 ω q.2.1 : ℝ)^ (1:ℝ) *
        max m 0 - f q.2.1 * (amplitude b.scheme γ v q.1 ω q.2.1 : ℝ)^ (1:ℝ) * max q.2.2 0 else 0) = _
      rw [Real.rpow_one,eh,max_eq_left hm'.le,max_eq_left hz.le,mul_sub]
    have hd : Gate.changedMass α c b.ξ γ (Gate.sample N s hh x hc g 0) (Gate.markAt N s hh x hc) ω =
        Gate.active b.ξ γ (v q.1 ω q.2.1) * (m - q.2.2) := by
      rw [Gate.changedMass,Gate.markAt,Gate.sample_eq N s hh x hc _ _ ω hp hl,
        Gate.sample_eq N s hh x hc _ _ ω hp hl,eg]
      rw [show m = _ from hu]
      rfl
    have hk : 0 < q.1 := ht
    rw [eval t,eval 0,hd,ENNReal.toReal_ofReal (mul_nonneg h0 (sub_nonneg.mpr hm.le)),e]
    change _ = _ * block 0 t f (q.1,q.2.1)
    by_cases hb : q.1 ≤ t <;> simp [block,indicator,hk,hb,hk.not_ge]
    ring
  · simp [Gate.changedMass,Gate.active,Gate.sample,localEffect,hn]

end DotCM.Fields
#check @DotCM.Fields.charge_test
#print axioms DotCM.Fields.charge_test
#check @DotCM.Fields.charge_identity
#print axioms DotCM.Fields.charge_identity
