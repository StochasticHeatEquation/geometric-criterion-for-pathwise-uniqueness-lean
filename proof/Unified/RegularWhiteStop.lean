import Unified.RegularWhiteClock
import Unified.TailFinite

/-! Locality on the whole stochastic interval and a singleton application
of the finite-dimensional maximal inequality, including the √2 factor. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ → ℝ}

theorem white_stop_local (hL : LocallySquareIntegrable P H) (τ : Ω → WithTop ℝ≥0) :
    LocallySquareIntegrable P (stopField τ H) := by
  intro t
  filter_upwards [hL t] with ω hw
  refine ne_top_of_le_ne_top hw (lintegral_mono fun s => lintegral_mono fun y => ?_)
  simp only [stopField]
  split_ifs <;> simp

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (W : WhiteNoise P F)

theorem white_stop (h : PredictableField F H) (hL : LocallySquareIntegrable P H)
    (T : ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ τ ω →
      localIntegral W h hL T ω =
        localIntegral W (h.stopField hτ) (white_stop_local hL τ) T ω := by
  let σ := fun n ω => min (energyStop H n ω) (τ ω)
  have hs (n : ℕ) : IsStoppingTime F (σ n) := (h.isStoppingTime_energyStop n).min hτ
  have h1 (n : ℕ) : stopField (σ n) (stopField τ H) = stopField (σ n) H :=
    stopField_stopField (fun _ => min_le_right ..)
  have hm (n : ℕ) : MemLp (zeroExtendField (stopField (σ n) H))
      2 (volume.prod (P.prod volume)) := by
    rw [← stopField_stopField (σ := σ n) (τ := energyStop H n) (fun _ => min_le_left ..)]
    exact stopField_memLp (hs n) (h.memLp_energyStop n)
  have hm' (n : ℕ) : MemLp (zeroExtendField (stopField (σ n) (stopField τ H)))
      2 (volume.prod (P.prod volume)) := by rw [h1]; exact hm n
  filter_upwards [(hL.isLocalizingSequence h).tendsto_top,
    ae_all_iff.mpr fun n => localIntegral_agrees_stop W h hL (hs n) (hm n) T,
    ae_all_iff.mpr fun n => localIntegral_agrees_stop W (h.stopField hτ)
      (white_stop_local hL τ) (hs n) (hm' n) T] with ω hw hi hj ht
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have hσ : (T : WithTop ℝ≥0) ≤ σ n ω := le_min hn.le ht
  have he : integralUpTo W ((h.stopField hτ).stopField (hs n)) (hm' n) T =
      integralUpTo W (h.stopField (hs n)) (hm n) T := by congr 1; exact h1 n
  rw [hi n hσ,hj n hσ,he]

open Tail in
theorem white_moment (h : PredictableField F H) (hL : LocallySquareIntegrable P H)
    (T : ℝ≥0) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω, ENNReal.ofReal |Real.sqrt 2 * localIntegral W h hL T ω| ^ q ∂P) ≤
      ENNReal.ofReal (gaussConst q) * ∫⁻ ω, Tail.clock 2 0 T H ω ^ (q/2) ∂P := by
  let V : ℝ≥0 → Ω → ℝ → EuclideanSpace ℝ Unit :=
    fun s ω y => WithLp.toLp 2 (fun _ => H s ω y)
  have hv : ∀ i, PredictableField F (coord V i) := fun _ => h
  have hl : ∀ i, LocallySquareIntegrable P (coord V i) := fun _ => hL
  have he (ω : Ω) : energy V T ω = Tail.clock 2 0 T H ω := by
    rw [energy_eq hv]
    simp only [Fintype.sum_unique,coord,V,pathEnergy,spatialEnergy,
      Tail.clock,NNReal.coe_zero,ENNReal.rpow_two,eNorm_pow]
  simp_rw [← he]
  refine (lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ (zero_le_one.trans hq)).trans
    (finite_max W hv hl T hq)
  refine le_iSup₂_of_le T le_rfl ?_
  rw [← Real.norm_eq_abs,ofReal_norm]
  exact eNorm_le_iff_norm_le.mpr (PiLp.norm_apply_le (Z W hv hl T ω) ())

end Unified.Regular
#print axioms Unified.Regular.white_stop
#print axioms Unified.Regular.white_moment
