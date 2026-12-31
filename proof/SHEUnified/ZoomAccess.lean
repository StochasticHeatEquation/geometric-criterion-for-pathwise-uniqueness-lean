import Unified.Local17.PositiveBoxes
import Unified.Local18.BoxLower

/-! Restrict the finite family to one test. The heat moment is retained.
The lower bound can depend on the delay, the box, the target and the test. -/
open MeasureTheory ProbabilityTheory Set Unified
open scoped NNReal ENNReal

namespace SHEUnified.ZoomAccess

theorem oneTest {K : Local17.Physical.Law} [∀ t, IsMarkovKernel (K t)]
    {k b L : ℝ} (access : Local17.Physical.zoomAccess K k b) (hL : 0 < L) :
    Local18.oneTestAccess
      (fun μ => (K (1-b).toNNReal μ).map (Local17.Physical.focus b k 0)) L := by
  intro ne π hπ g hg e he
  have liftBox : ∀ μ ∈ Local18.box L, ∃ ν ∈
      Local17.box Local17.Physical.Y Local17.Physical.Z L, ν.val = μ := by
    intro μ hμ
    exact ⟨⟨μ, Local18.hitBox_nonzero hL hμ⟩, ⟨hμ.2, hμ.1⟩, rfl⟩
  obtain ⟨μ₀, h₀⟩ := ne
  obtain ⟨ν₀, hv₀, _⟩ := liftBox μ₀ h₀
  obtain ⟨p, hp, bound⟩ := access L hL ⟨ν₀, hv₀⟩ ⟨π, hπ⟩ 1
    (fun _ => g) (fun _ => hg.1) (fun _ => hg.2) e he
  refine ⟨p, hp, ?_⟩
  intro μ hμ
  obtain ⟨ν, hv, rfl⟩ := liftBox μ hμ
  let f := Local17.Physical.focus b k 0
  let P := K (1-b).toNNReal ν.val
  have mf : Measurable f := Local17.Physical.focus_meas _ _ _
  haveI : IsProbabilityMeasure P := by unfold P; infer_instance
  haveI : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have low : ENNReal.ofReal p ≤ (P.map f) (Local18.nearTest π g e) := by
    refine (bound ν hv).trans (le_trans (measure_mono ?_) (Measure.le_map_apply mf.aemeasurable _))
    intro η hη
    exact ⟨hη.2 (0 : Fin 1), hη.1⟩
  exact (ENNReal.toReal_ofReal hp.le).symm.le.trans
    (ENNReal.toReal_mono (measure_ne_top (P.map f) _) low)

theorem zoom {K : Local17.Physical.Law} [∀ t, IsMarkovKernel (K t)] {k : ℝ}
    (access : ∀ b ∈ Local18.delays, Local17.Physical.zoomAccess K k b) :
    Local18.zoomAccess K (fun b => Local17.Physical.focus b k 0) := by
  intro b hb L hL
  exact oneTest (access b hb) hL

theorem reach {K : Local17.Physical.Law} [∀ t, IsMarkovKernel (K t)] {k : ℝ}
    (inputs : Local18.ZoomInputs K (fun b => Local17.Physical.focus b k 0))
    (access : ∀ b ∈ Local18.delays, Local17.Physical.zoomAccess K k b) :
    Local18.targetReach K (fun b => Local17.Physical.focus b k 0) :=
  Local18.reach_from_zoom inputs (zoom access)

end SHEUnified.ZoomAccess
