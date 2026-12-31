import Unified.DotTakeover.OrdinaryWindowLawHelpers
import Dot03Bridge.Group13Adapter

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open TruncatedSpectral
set_option maxHeartbeats 1000000

/-- Direct projection of the independently verified original bridge infimum
estimate at beta=1/2. Same physical heat mean, horizon, actual state, and
uniform constants; no separate half-drop assumption. -/
theorem uniform_bridge_original {α γ : ℝ} (ha : RootAux.Admissible α γ) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ UniformBridge α γ (SHEClosed.Joint.scaling α γ) C c := by
  obtain ⟨c,C,hc,hC,hBridge⟩ := Dot03Bridge.bridge_descent_original.{0}
    ha.lower ha.upper ha.power ha.sub (β:=1/2) (by norm_num)
  refine ⟨C,c,hC.le,hc,?_⟩
  intro Ω m P pprob F hFc hFr dr b X u μ sol
  intro H hH T ht x
  let Hn := H.toNNReal
  have hnn : 0<Hn := Real.toNNReal_pos.mpr hH
  have hcoe : (Hn:ℝ)=H := Real.coe_toNNReal _ hH.le
  have hT : T<Hn := NNReal.coe_lt_coe.mp (by rwa [hcoe])
  obtain ⟨_,_,_,_,_,hDrop⟩ := hBridge sol Hn hnn
  have hDrop' := (hDrop x).2.2
  have hnorm : 0<H^(-SHEClosed.Joint.scaling α γ) := Real.rpow_pos_of_pos hH _
  have hsub : {w | heatRead H (SHEClosed.Joint.scaling α γ) (H-(T:ℝ)) x (X T w) ≤
      heatRead H (SHEClosed.Joint.scaling α γ) H x μ/2} ⊆
      Dot03Bridge.dropEvent X hnn x ((1/2)*HeatStart.evolve μ Hn x) := by
    intro w hw
    have hp : HeatStart.evolve (X T w) (H-(T:ℝ)) x ≤ (1/2)*HeatStart.evolve μ H x := by
      have h := hw
      change heatRead H (SHEClosed.Joint.scaling α γ) (H-(T:ℝ)) x (X T w) ≤
        heatRead H (SHEClosed.Joint.scaling α γ) H x μ/2 at h
      unfold heatRead at h
      by_contra! bad
      have hstrict := mul_lt_mul_of_pos_left bad hnorm
      nlinarith only [h,hstrict]
    unfold Dot03Bridge.dropEvent
    change (⨅ s : Icc (0:ℝ≥0) Hn, Dot03Bridge.bridge X hnn x s.val w)≤(1/2)*HeatStart.evolve μ Hn x
    have hbd : BddBelow (range (fun s : Icc (0:ℝ≥0) Hn => Dot03Bridge.bridge X hnn x s.val w)) :=
      ⟨0, by rintro y ⟨s,rfl⟩; exact Dot03Bridge.bridge_nonneg X hnn x s.val w⟩
    refine (ciInf_le hbd ⟨T,bot_le,hT.le⟩).trans ?_
    rw [Dot03Bridge.bridge,if_pos hT,Unified.Local18.Backward.Pinned.back,hcoe]
    exact hp
  have heq : HeatStart.evolve μ Hn x / (Hn:ℝ) ^ (Unified.Local17.Physical.powerIndex α γ) =
      heatRead H (SHEClosed.Joint.scaling α γ) H x μ := by
    rw [hcoe,heatRead,show Unified.Local17.Physical.powerIndex α γ = SHEClosed.Joint.scaling α γ from rfl,
      Real.rpow_neg hH.le,div_eq_mul_inv,mul_comm]
  exact (measureReal_mono hsub).trans (by simpa only [heq] using hDrop')

end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.uniform_bridge_original

