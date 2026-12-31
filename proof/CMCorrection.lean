import CMWhite

/-! Absolute integrability of the drift on every finite strip, for any
locally square integrable predictable field. This applies in particular
to the translated test integrands in CMSource. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsRightContinuous] [F.IsComplete P]

theorem direction_local (φ : PlaneL) {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H)
    (l : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn
      (fun z : Plane => H z.1.toNNReal ω z.2 * φ z)
      (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)) volume) ∧
      Continuous (directionIntegral φ H ω) := by
  let G := fun n => stopField (energyStop H n) H
  have hm (n : ℕ) := h.memLp_energyStop (P:=P) n
  filter_upwards [(l.isLocalizingSequence h).tendsto_top,
    ae_all_iff.mpr fun n => (product_mem φ (hm n)).prod_right_ae,
    ae_all_iff.mpr fun n => correction_window φ (hm n)] with ω hs hi hc
  have hn (t : ℝ≥0) : ∃ n, (t : WithTop ℝ≥0) < energyStop H n ω :=
    (hs.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  constructor
  · intro t
    obtain ⟨n,hnt⟩ := hn t
    let A : Set Plane := Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)
    have ha : MeasurableSet A := measurable_fst measurableSet_Ioc
    refine (hi n).integrableOn.congr_fun ?_ ha
    intro z hz
    have e : z.1 ∈ Ioc (0:ℝ) (t:ℝ) := hz
    have hp := Real.toNNReal_pos.mpr e.1
    have he := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr e.2)).trans hnt.le
    change zeroExtendField (stopField (energyStop H n) H) (z.1,ω,z.2) * φ z = _
    simp only [zeroExtendField,ite_eq_left e.1.le,stopField,ite_eq_left (And.intro hp he)]
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n,hnt⟩ := hn (t+1)
    have he : directionIntegral φ H ω =ᶠ[𝓝 t] directionIntegral φ (G n) ω := by
      filter_upwards [gt_mem_nhds (show t < t+1 from lt_add_one t)] with s hs
      exact (remove_stop H (energyStop H n) φ ω s
        ((WithTop.coe_le_coe.mpr hs.le).trans hnt.le)).symm
    exact (hc n).1.continuousAt.congr he.symm

end DotCM
#check @DotCM.direction_local
#print axioms DotCM.direction_local
