import L43L17.Closed
import Unified.Theory07.SwitchBoundary
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Theory07.Killing Unified.DotTakeover.L44 SHEUnified.R2
namespace DS5.RealRows.Same43
set_option maxHeartbeats 2400000
universe u
variable {Ω : Type u} {K q : ℝ} {j i : ℕ} {t r : ℝ≥0} {p : Origin Ω K q j} {y : ℝ}

open Unified.Theory10.Window
theorem close_back {b : ℝ≥0} (w : PathR) (hr : 0 < b)
    (hi : i ∈ Finset.Icc 1 j) (he : ((r+b : ℝ≥0) : ℝ) = v j (i-1))
    (ht : ((r+b : ℝ≥0) : ℝ) ≤ ((2-p.t:ℝ≥0) : ℝ))
    (h : ∀ a ≤ b, (r+a,y+w a) ∈ elapsed p) :
    |y+w b-p.x| ≤ radius K q i := by
  let a := (v j i).toNNReal-r
  have ha : a < b := by
    have hu : (v j i).toNNReal < r+b := by
      change ((v j i).toNNReal : ℝ) < ((r+b:ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ (v_nonneg (Finset.mem_Icc.mp hi).2),he]
      exact switch_lt (Finset.mem_Icc.mp hi).1 _
    rcases le_total r (v j i).toNNReal with hh|hh
    · exact (tsub_lt_iff_right hh).mpr (by rwa [add_comm])
    simpa only [a,tsub_eq_zero_of_le hh] using hr
  have hc : IsClosed {a : ℝ≥0 | |y+w a-p.x| ≤ radius K q i} :=
    isClosed_le ((continuous_const.add w.continuous).sub continuous_const).abs continuous_const
  have inside : Ico a b ⊆ {a : ℝ≥0 | |y+w a-p.x| ≤ radius K q i} := by
    intro z hz
    have lo := tsub_le_iff_right.mp hz.1
    rw [add_comm] at lo
    have hi' : ((r+z:ℝ≥0):ℝ) < ((r+b:ℝ≥0):ℝ) := NNReal.coe_lt_coe.mpr (by gcongr; exact hz.2)
    change |y+w z-p.x| ≤ radius K q i
    apply le_of_lt
    apply elapsed_iff.mp (h z hz.2.le) i hi
    exact ⟨Real.toNNReal_le_iff_le_coe.mp lo,hi'.le.trans ht,Or.inl (hi'.trans_eq he)⟩
  have hh := closure_minimal inside hc
  rw [closure_Ico ha.ne] at hh
  exact hh (right_mem_Icc.mpr ha.le)

theorem same_survival (hy : (r,y) ∈ sealed p) (b : ℝ≥0) :
    survive45 (sealed p) r b y = survive45 (elapsed p) r b y := by
  have clear : ∀ᵐ w ∂Wiener, ∀ i : ℕ, 0 < (v j (i-1)).toNNReal-r →
      |y + w ((v j (i-1)).toNNReal-r)-p.x| ≠ radius K q i := by
    apply ae_all_iff.mpr
    intro i
    by_cases hp : 0 < (v j (i-1)).toNNReal-r
    · filter_upwards [boundary_clear Wiener_brownian hp (y-p.x) (radius K q i)] with w hw _
      rw [show y+w ((v j (i-1)).toNNReal-r)-p.x =
        y-p.x+coord ((v j (i-1)).toNNReal-r) w by unfold coord; ring]
      exact hw
    exact ae_of_all _ fun _ h => (hp h).elim
  have both : event45 (sealed p) r b y =ᵐ[Wiener] event45 (elapsed p) r b y := by
    filter_upwards [clear,Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw h₀
    constructor
    · exact fun h a ha => sealed_sub p (h a ha)
    intro h a ha
    by_cases hz : a = 0
    · subst a
      change w 0 = 0 at h₀
      simpa only [h₀,add_zero] using hy
    intro i hi hit
    change r+a ∈ closedStage j i ((2-p.t:ℝ≥0):ℝ) at hit
    rcases hit.2.2.eq_or_lt with he|he
    · have eq : (v j (i-1)).toNNReal-r = a := by
        rw [← he,Real.toNNReal_coe,add_tsub_cancel_left]
      have ne := hw i
      rw [eq] at ne
      have hp : 0 < a := pos_of_ne_zero hz
      exact (close_back w hp hi he hit.2.1 (fun z hza => h z (hza.trans ha))).lt_of_ne (ne hp)
    exact elapsed_iff.mp (h a ha) i hi ⟨hit.1,hit.2.1,Or.inl he⟩
  exact congrArg ENNReal.toReal (measure_congr both)

end DS5.RealRows.Same43
