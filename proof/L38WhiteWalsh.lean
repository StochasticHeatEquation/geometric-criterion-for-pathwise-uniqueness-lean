import Unified.Theory05.WalshConcrete
import Unified.Theory05.GridIto
import SheTheorem.WalshBracket

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory13.DC30

namespace WhiteSite
open Theory05.Walsh Theory05.Levy Theory05.Walsh.Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}

/-- Finite Walsh linearity on the original filtered space. The exceptional set
is independent of time, so evaluation at a random time is allowed. -/
theorem integral_mixture {d : ℕ} {H : Fin d → Theory05.Walsh.Field Ω}
    (p : ∀ i, PredictableField F (H i)) (l : ∀ i, LocallySquareIntegrable P (H i))
    (c : Fin d → ℝ) (J : ℝ≥0 → Ω → Fin d → ℝ)
    (hj : ∀ i, IsLocalIntegral W (p i) (fun t ω => J t ω i)) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W (pred_mix p c) (local_mix p l c) t ω =
      ∑ i, c i * J t ω i := by
  have je := ae_all_iff.mpr (fun i =>
    localIntegral_unique W (p i) (l i) (hj i) (localIntegral_spec W (p i) (l i)).1)
  obtain ⟨τ,hτ,hg⟩ := common p l
  filter_upwards [je,hτ.tendsto_top,ae_all_iff.mpr fun n => ae_all_iff.mpr fun i =>
    stopped_mix (scalar W) p l c (hτ.isStoppingTime n) (hg n) (denseSeq ℝ≥0 i)]
    with ω jw ht hall
  have hc : Continuous (fun t => ∑ i, c i * J t ω i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hj i).1 ω)
  refine congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W (pred_mix p c) (local_mix p l c)).1.1 ω) hc (funext fun i => ?_))
  let t := denseSeq ℝ≥0 i
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have he := hall n i
  rw [stoppedProcess_eq_of_le hn.le,stoppedProcess_eq_of_le hn.le] at he
  change localIntegral W (pred_mix p c) (local_mix p l c) t ω = ∑ j, c j * J t ω j
  rw [show (∑ j, c j * J t ω j) = project (sample W p l) c t ω from
    Finset.sum_congr rfl fun j _ => congrArg (fun a => c j * a) (jw j t)]
  exact he

/-- The real exponential test applied to the actual scalar integral and its
compensated square. The finite caps are stopping times even off the good set. -/
theorem localized_exponential {K : Theory05.Walsh.Field Ω} (W : WhiteNoise P F)
    (p : PredictableField F K) (l : LocallySquareIntegrable P K) (T : ℝ≥0) (g : ℝ) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, T ≤ τ n ω) ∧
      ∀ n, Martingale (fun t ω => Real.exp (-g -
        localIntegral W p l (min t (τ n ω)) ω - realEnergy K (min t (τ n ω)) ω / 2)) F P := by
  have x := localIntegral_spec W p l
  obtain ⟨qz,_,reg,quad⟩ := localIntegral_bracket W p l
  have qa : Adapted F (realEnergy K) := fun t => (p.measurable_pathEnergy t).ennreal_toReal
  obtain ⟨σ,hσ,mart⟩ := real_ito (F := F) (P := P) (localIntegral W p l) (realEnergy K)
    x.2.1 qz (fun t => (x.2.2.1 t).measurable) qa (ae_of_all _ x.1.1)
    (reg.mono fun _ h => ⟨h.1,h.2.1⟩) x.2.2.2.1 quad T 1 (fun _ => modeTest (-1))
  let τ := fun n ω => timeCap (σ n ω) T
  have coe (n : ℕ) (ω : Ω) : (τ n ω : WithTop ℝ≥0) = min (T : WithTop ℝ≥0) (σ n ω) :=
    cap_coe _ _
  refine ⟨τ,?_,?_,?_⟩
  · intro n
    rw [funext (coe n)]
    exact (isStoppingTime_const F T).min (hσ.isStoppingTime n)
  · filter_upwards [hσ.tendsto_top] with ω ht
    filter_upwards [ht.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n hn
    apply WithTop.coe_le_coe.mp
    rw [coe, min_eq_left hn.le]
  · intro n
    have h := mart n 0
    rw [real_cancel] at h
    have he : (fun t ω => Real.exp (-g - localIntegral W p l (min t (τ n ω)) ω -
        realEnergy K (min t (τ n ω)) ω / 2)) =
        Real.exp (-g) • stoppedProcess
          (cap (fun t ω => mode (-1) (realEnergy K t ω) (localIntegral W p l t ω)) T)
          (σ n) := by
      funext t ω
      have e : min (timeCap (σ n ω) t) T = min t (τ n ω) := by
        apply WithTop.coe_injective
        rw [WithTop.coe_min,cap_coe,WithTop.coe_min,coe]
        rw [min_right_comm,min_assoc]
      change _ = Real.exp (-g) * mode (-1)
        (realEnergy K (min (timeCap (σ n ω) t) T) ω)
        (localIntegral W p l (min (timeCap (σ n ω) t) T) ω)
      rw [e,mode,← Real.exp_add]
      congr 1
      ring
    rw [he]
    exact h.smul (Real.exp (-g))

end WhiteSite
end Unified.Theory13.DC30
