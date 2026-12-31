import Actual13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

def LeftMeasure (X : Unified.Paths.Process Ω) (o : Ω) (t : ℝ) : Measure ℝ :=
  preState X (o,t)

theorem past {o : Ω} (cy : IsCadlag (fun t => X t o)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℝ => X s.toNNReal o) (𝓝[<] t) (𝓝 (preState X (o,t))) := by
  refine (cy.tendsto_nhdsLT_leftLim t.toNNReal).comp (f := Real.toNNReal) ?_
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(show Continuous Real.toNNReal by fun_prop).continuousWithinAt,?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  change s.toNNReal < t.toNNReal
  exact Real.toNNReal_lt_toNNReal_iff ht |>.mpr hs.2

theorem mass_real {o : Ω} (r : Realized D X u a j T o)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) : D.mass o s = (X s.toNNReal o).mass := by
  have e := r.mass s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans_eq r.horizon))
  rwa [Real.coe_toNNReal _ hs.1] at e

theorem z_real {o : Ω} (r : Realized D X u a j T o) (ha : 0 < a)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) : D.Z o s = anchor a (X s.toNNReal o) := by
  have e := r.z s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans_eq r.horizon))
  rwa [Real.coe_toNNReal _ hs.1,anchor_eq ha] at e

theorem past_mass {o : Ω} (r : Realized D X u a j T o)
    (cy : IsCadlag (fun t => X t o)) {t : ℝ} (ht : t ∈ Ioc 0 D.T) :
    ∃ l : ℝ, Tendsto (D.mass o) (𝓝[<] t) (𝓝 l) := by
  refine ⟨(preState X (o,t)).mass,
    (((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
      (past cy ht.1)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact (mass_real r ⟨hs.1.le,hs.2.le.trans ht.2⟩).symm

theorem past_anchor {o : Ω} (r : Realized D X u a j T o) (ha : 0 < a)
    (cy : IsCadlag (fun t => X t o)) {t : ℝ} (ht : t ∈ Ioc 0 D.T) :
    Tendsto (D.Z o) (𝓝[<] t) (𝓝 (∫ y, witnessHeat a y ∂LeftMeasure X o t)) := by
  rw [LeftMeasure,anchor_eq ha]
  apply (((anchor_continuous ha).tendsto _).comp (past cy ht.1)).congr'
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact (z_real r ha ⟨hs.1.le,hs.2.le.trans ht.2⟩).symm

theorem gaussian_order {o : Ω} (cy : Continuous (fun t => X t o)) (s : ℝ) :
    LeftMeasure X o s = (X s.toNNReal o : Measure ℝ) := by
  unfold LeftMeasure preState
  exact congrArg FiniteMeasure.toMeasure (cy.continuousWithinAt.leftLim_eq)
