import DS5Fibre

/-! Independence for the full prescribed input arrays, including compensated
    rectangle integrals and the entire rational count family. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Unified Unified.Stable SheTheorem
open DS5.Box DS5.Moments DS5.Gauss DS5.Mass
open Unified.Couple (whiteCode)
open Group17.StableArray
open scoped NNReal ENNReal
namespace DS5.Freeze
set_option maxHeartbeats 480000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Ξ : Type*} [MeasurableSpace Ξ] {Z : Ω → Ξ}
  {g : Ω → FiniteMeasure ℝ} {a : Index} {γ q K L : ℝ}

theorem white_input (W : WhiteNoise P F) :
    Indep (F 0) (MeasurableSpace.comap (whiteCode W) inferInstance) P := by
  have h (A : PositiveSet) : Measurable[futureNoise W.value 0] (W.value A.val) :=
    Measurable.of_comap_le (le_iSup (fun B : PositiveSet =>
      MeasurableSpace.comap (W.value B.val) inferInstance) A)
  have hx : Measurable[futureNoise W.value 0] (whiteCode W) := by
    letI : MeasurableSpace Ω := futureNoise W.value 0
    exact measurable_pi_iff.mpr fun i => h (positiveIndex i)
  exact indep_of_indep_of_le (W.future 0) le_rfl hx.comap_le

theorem stable_input (D : MarkedPRM a P F) :
    Indep (F 0) (MeasurableSpace.comap (fullArray D .all) inferInstance) P := by
  have h := future_indep D 0 le_rfl
  rw [Rat.cast_zero,Real.toNNReal_zero] at h
  apply indep_of_indep_of_le h le_rfl
  apply measurable_iff_comap_le.mp
  have hx (i : Sheet .all) :
      Measurable[evaluations D (.future 0)] (boxValue D (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2) := by
    refine boxValue_meas D ?_ _ _
    intro t ht
    change ((0:ℚ):ℝ) < (t:ℝ)
    rw [Rat.cast_zero]
    exact NNReal.coe_pos.mpr (lt_of_le_of_lt bot_le ht.1)
  have hy (i : Address .all) :
      Measurable[evaluations D (.future 0)] (D.count (asWindow a i)) := by
    refine window_count D _ ?_
    intro p hp
    change ((0:ℚ):ℝ) < (p.1:ℝ)
    exact lt_of_le_of_lt (Rat.cast_le.mpr i.property.1) hp.1.1
  letI : MeasurableSpace Ω := evaluations D (.future 0)
  exact (measurable_pi_iff.mpr hx).prodMk
    (measurable_pi_iff.mpr fun i => (measurable_of_countable _).comp (hy i))

def Deterministic (P : Measure Ω) (F : Filtration ℝ≥0 m) (Z : Ω → Ξ)
    (V : Paths.Field (FiniteMeasure ℝ × Ξ)) (L γ q K : ℝ) : Prop :=
  ∀ x ∈ Local18.box L, ∃ Y : Paths.Process Ω,
    let u := rule V (fun _ => x) Z
    Adapted F Y ∧ (∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) ∧ Paths.RepresentsLeft P Y u ∧
    Paths.PredictableField F.predictable u ∧ Bridge P Y ∧ Clock P F (fun _ => x) Y γ q K

theorem random_fields (hL : 0 < L) (hg : 0 < γ) (hq : 1 < q) (hk : 0 ≤ K) :
    ∃ d H : ℝ, 0 < d ∧ 0 ≤ H ∧
      ∀ (Z : Ω → Ξ) (V : Paths.Field (FiniteMeasure ℝ × Ξ)) (g : Ω → FiniteMeasure ℝ),
        Measurable Z → Indep (F 0) (MeasurableSpace.comap Z inferInstance) P →
        Measurable (fld V) → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Deterministic P F Z V L γ q K → FieldBounds P F (rule V g Z) q d H := by
  obtain ⟨d,H,hd,hh,h⟩ := uniform_fields (P:=P) (F:=F) hL hg (zero_lt_one.trans hq) hk
  refine ⟨d,H,hd,hh,?_⟩
  intro Z V g mz hi mv mg hb he
  refine conditional_field mg mz hi mv hq ?_
  filter_upwards [hb] with ω hw
  obtain ⟨Y,ma,hc,hl,hu,hb',hk'⟩ := he (g ω) hw
  exact h (fun _ => g ω) _ (ae_of_all _ fun _ => hw) hu (ordinary_poles ma hc hl hu hb' hk')

#print axioms white_input
#print axioms stable_input
#print axioms random_fields
end DS5.Freeze
