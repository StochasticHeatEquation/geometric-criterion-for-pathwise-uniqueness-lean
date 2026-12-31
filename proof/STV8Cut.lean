import STV8Elapsed

/-! Convert the unshifted entrance data used by L15 to V8 starts.
Space translation applies to the finite state and the probability
measure simultaneously and does not change the two masses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    {α γ ρ x ξ c C H q : ℝ} {U : Set ℝ}
    {A : Set Ω} {t : ℝ≥0} {θ η : Ω → Ω} {π : Ω → Measure ℝ} {d : Ω → ℝ}
    {J : ℕ} {p₁ p₂ : Paths.Field Ω}

def exitState (A : Set Ω) (X : Paths.Process Ω) (t : ℝ≥0) (θ : Ω → Ω) :=
  A.indicator (fun w => X t (θ w))

def move (x : ℝ) (ν : Measure ℝ) := ν.map (fun y => y-x)

theorem move_meas (x : ℝ) : Measurable (move x) := by
  have h : Measurable (fun y : ℝ => y-x) := measurable_id.sub measurable_const
  apply Measure.measurable_of_measurable_coe
  intro S hs
  simp only [move,Measure.map_apply h hs]
  exact Measure.measurable_coe (h hs)

omit m in
theorem centered_initial (x : ℝ) (A : Set Ω) (X : Paths.Process Ω) (t : ℝ≥0)
    (θ : Ω → Ω) (w : Ω) :
    (centeredCut x A X t θ 0 w).toMeasure = move x (exitState A X t θ w).toMeasure := by
  simp only [centeredCut,add_zero,exitState,FiniteMeasure.toMeasure_map,move]

omit m in
theorem centered_off {w : Ω} (hw : w ∉ A) (θ : Ω → Ω) (v : ℝ≥0) :
    centeredCut x A X t θ v w = 0 := by
  apply FiniteMeasure.toMeasure_injective
  simp [centeredCut,hw]

theorem starts_of_seed [F.IsComplete P] [F.IsRightContinuous]
    {N : ClockRoot.Driver P (post F t) α}
    (hp : DrivenPair N U ξ γ (centeredCut x A X t θ) (centeredCut x A X t η) p₁ p₂)
    (ha : MeasurableSet[F t] A) (hd : Measurable[F t] d) (hm : Measurable[F t] π)
    (ho : ∀ w, w ∉ A → d w = 0)
    (hs : ∀ᵐ w ∂P.restrict A,
      let lo := exitState A X t η w
      let up := exitState A X t θ w
      0 < d w ∧ c*(s J)^(scaling α γ+1/2) ≤ d w ∧
      d w ≤ C*(s J)^(scaling α γ+1/2) ∧ IsProbabilityMeasure (π w) ∧
      up.toMeasure = lo.toMeasure + ENNReal.ofReal (d w) • π w ∧
      (∫⁻ y, ENNReal.ofReal ((y-0)^4) ∂move x (π w)) ≤ ENNReal.ofReal (C*(s J)^2) ∧
      ∀ l : ℝ, s J ≤ l → l ≤ 1 →
        (∫ y, heatKernel (100*l) (0-y) ∂move x lo.toMeasure) ≤ C*l^(scaling α γ)) :
    Starts P (post F t) (centeredCut x A X t θ) (centeredCut x A X t η) A
      (centeredCut x A X t η 0) d (fun w => move x (π w)) J c C (scaling α γ) := by
  have h0 : post F t 0 = F t := (Shift.const F t 0).trans (by rw [add_zero])
  have ha' : MeasurableSet[post F t 0] A := h0.symm ▸ ha
  refine ⟨ha',fun V hV => ha'.inter (hp.lower.adapted 0 hV),?_,?_,?_,?_⟩
  · intro V hV
    rw [h0]
    exact ha.inter (hd hV)
  · intro V hV
    rw [h0]
    exact ha.inter (((move_meas x).comp hm) hV)
  · exact ae_of_all _ fun w hw => ⟨ho w hw,fun v => ⟨centered_off hw θ v,centered_off hw η v⟩⟩
  filter_upwards [(ae_restrict_iff' (F.le _ _ ha)).mp hs] with w hw hwA
  obtain ⟨_,hl,hu,hπ,he,hf,hbase⟩ := hw hwA
  have h : Measurable (fun y : ℝ => y-x) := measurable_id.sub measurable_const
  refine ⟨rfl,?_,?_,hl,hu,?_,?_⟩
  · rw [centered_initial,centered_initial,move,move,move,he,
      Measure.map_add _ _ h,Measure.map_smul _ h.aemeasurable]
  · constructor
    rw [move,Measure.map_apply h MeasurableSet.univ,preimage_univ]
    exact hπ.measure_univ
  · simpa only [sub_zero] using hf
  · intro l hle
    rw [centered_initial]
    exact hbase l hle.1 hle.2

theorem elapsed_white (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} 2 γ ρ) (hstrict : scaling 2 γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling 2 γ + 1/2 < H)
    (growth : OrderedGrowth.{0,z} 2 γ ρ) :
    ElapsedBounds.{v,w} (whiteMaps γ) 2 γ c C H q :=
  (success_white hg hg' hρ hstrict hc hC hq hH growth).elapsed
    (white_realizes ⟨by norm_num,le_rfl,hg,hg'⟩) hc

theorem elapsed_marked (a : Stable.Index) (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} a.val γ ρ) (hstrict : scaling a.val γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling a.val γ + 1/2 < H)
    (growth : OrderedGrowth.{0,z} a.val γ ρ) :
    ElapsedBounds.{v,w} (markMaps a γ) a.val γ c C H q :=
  (success_marked a hg hg' hρ hstrict hc hC hq hH growth).elapsed
    (marked_realizes a ⟨a.property.1,a.property.2.le,hg,hg'⟩) hc

end DS5.Success.V8

#check @DS5.Success.V8.starts_of_seed
#print axioms DS5.Success.V8.starts_of_seed
#check @DS5.Success.V8.elapsed_white
#print axioms DS5.Success.V8.elapsed_white
#check @DS5.Success.V8.elapsed_marked
#print axioms DS5.Success.V8.elapsed_marked
