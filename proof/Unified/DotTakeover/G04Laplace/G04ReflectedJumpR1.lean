import Unified.DotTakeover.G04Laplace.G04GridStepMeasR2
import Unified.DotTakeover.G04Laplace.G04DualOccAER2
import Unified.Local17.PinSHEClosedConditionalJumps
open MeasureTheory Set Filter Unified G17Closed.Conditional
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Grid

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω}
    {σ : E → WithTop ℝ≥0} {v : Paths.Field E} {α : ℝ} {R T : ℝ≥0}

/-- The existing actual càdlàg jump-null theorem, reordered by Fubini
to deterministic positive times. A measurable version is used only for
Fubini and then eliminated on the common probability-one set. -/
theorem jump_null_time_first (ha : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ ω ∂P,
      Function.leftLim (fun t => X t ω) s.toNNReal = X s.toNNReal ω := by
  obtain ⟨Y,hm,hy,he⟩ := cadlag_version P X (fun t => (ha t).mono (F.le _) le_rfl) hc
  have hj := jump_null P Y hm (ae_of_all _ hy)
  have hmeas : MeasurableSet {p : Ω × ℝ |
      Function.leftLim (fun t => Y t p.1) p.2.toNNReal = Y p.2.toNNReal p.1} := by
    simpa only [Set.compl_setOf,not_not] using (measurable_jumps Y hm hy).compl
  have htime := (Measure.ae_ae_comm (μ:=P) (ν:=volume.restrict (Ioi (0:ℝ))) hmeas).mp
    ((Measure.ae_prod_iff_ae_ae hmeas).mp hj)
  filter_upwards [htime] with s hs
  filter_upwards [hs,he] with ω hw he'
  simpa only [he'] using hw

/-- Actual reflected physical times remain strictly positive on the
interior time window; the true forward jump-null condition transfers to
all stopped occupation measures by their original density. -/
theorem reflected_jump_null (ha : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hTR : T < R) (ζ : E) :
    ∀ᵐ p ∂occ α v σ T ζ, ∀ᵐ ω ∂P,
      Function.leftLim (fun t => X t ω) ((R:ℝ)-p.1).toNNReal = X ((R:ℝ)-p.1).toNNReal ω := by
  have hr := (volume : Measure ℝ).measurePreserving_sub_left (R:ℝ)
  have hm : MapsTo (fun s : ℝ => (R:ℝ)-s) (Ioc (0:ℝ) (T:ℝ)) (Ioi 0) := by
    intro s hs
    exact sub_pos.mpr (hs.2.trans_lt (NNReal.coe_lt_coe.mpr hTR))
  have ht := (hr.quasiMeasurePreserving.restrict hm).ae (jump_null_time_first ha hc)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioc (0:ℝ) (T:ℝ)))
    (ν:=(volume : Measure ℝ))).ae ht
  exact (CompareBound.occupation_ac (α:=α) (v:=v) (σ:=σ) (T:=T) ζ).ae_le hprod

end G04.Dual.Grid
#print axioms G04.Dual.Grid.jump_null_time_first
#print axioms G04.Dual.Grid.reflected_jump_null
