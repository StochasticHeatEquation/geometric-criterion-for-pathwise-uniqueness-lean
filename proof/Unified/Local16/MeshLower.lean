import Unified.Local16.MeshMean

/-! Fatou bound on the actual jump sum under a law absolutely continuous
with respect to the original one. No independence under Q is required. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {Q : Measure Ω} [IsFiniteMeasure Q] {s t : ℝ≥0} {B : Set Ω}
  {L : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : Index}

def windowEnergy (D : MarkedPRM a P F) (L : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :=
  ∫⁻ p in {p : Point | p.1 ∈ Ioc s t},
    ENNReal.ofReal ((L p.1 ω - Function.leftLim (fun r => L r ω) p.1)^2) ∂D.N ω

theorem mesh_lower (D : MarkedPRM a P F) (hac : Q ≪ P)
    (hm : Martingale L F Q) (hi : ∀ r ≤ t, MemLp (L r) 2 Q)
    (hc : ∀ᵐ ω ∂Q, IsCadlag (fun r => L r ω)) (hst : s ≤ t) (hb : MeasurableSet[F s] B) :
    (∫⁻ ω in B, windowEnergy D L s t ω ∂Q) ≤ ENNReal.ofReal (∫ ω in B, (L t ω - L s ω)^2 ∂Q) := by
  have h (n) := mesh_mean hm hi hst hb n
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (μ := Q.restrict B)
    (u := atTop) (mesh_meas hm s t)).trans ((liminf_le_limsup).trans
      (limsup_le_of_le (h := Eventually.of_forall fun n => (h n).le))))
  apply ae_restrict_of_ae
  filter_upwards [hc,(unit_singletons D).filter_mono hac.ae_le,
    (time_simple D).filter_mono hac.ae_le,D.sigmaFinite_ae.filter_mono hac.ae_le] with ω hL hu hs hN
  exact capture_all hu hs hL s t

end Unified.Local16
