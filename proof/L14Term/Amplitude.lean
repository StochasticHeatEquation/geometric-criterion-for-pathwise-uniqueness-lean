import L14Term.Concentrated
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open scoped NNReal ENNReal
open SHEClosed.Conditional
namespace SHEUnified.L14Amplitude
variable {α γ x u v s t : ℝ}


theorem cap_limit {w : ℕ → ℝ≥0} {z : ℝ} (hw : Tendsto (fun n => (w n:ℝ)) atTop (𝓝 z))
    (hg : 0 < γ) (y : ℝ) :
    Tendsto (fun n => (coefficient (.power (α:=α)) γ (n+2) y (w n)).toReal)
      atTop (𝓝 (z^γ)) := by
  let d (n : ℕ) := (1:ℝ)/((n+2:ℕ):ℝ)
  have hd : Tendsto d atTop (𝓝 0) := by
    have tk : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact tendsto_const_nhds.div_atTop tk
  have lim := ((hw.add hd).rpow_const (Or.inr hg.le)).sub (hd.rpow_const (Or.inr hg.le))
  rw [add_zero, Real.zero_rpow hg.ne',sub_zero] at lim
  apply lim.congr'
  have tk : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  filter_upwards [tk.eventually (eventually_ge_atTop |y|),
    tk.eventually (eventually_ge_atTop (z+1)),hw.eventually (gt_mem_nhds
      (show z < z+1 by linarith))] with n hn hk hv
  have le : (w n:ℝ) ≤ ((n+2:ℕ):ℝ) := hv.le.trans hk
  simp only [coefficient,ite_eq_left hn,min_eq_left le]
  exact (ENNReal.toReal_ofReal (sub_nonneg.mpr
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (w n).property) hg.le))).symm

def gapPower (α γ : ℝ) (n : ℕ) (y : ℝ) (x u : ℝ≥0) : ℝ :=
  (coefficient (.power (α:=α)) γ (n+2) y x).toReal ^ α -
  (coefficient (.power (α:=α)) γ (n+2) y u).toReal ^ α

theorem gap_limit {w v : ℕ → ℝ≥0}
    (hw : Tendsto (fun n => (w n:ℝ)) atTop (𝓝 x))
    (hv : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 u)) (ha : 0 < α) (hg : 0 < γ) (y : ℝ) :
    Tendsto (fun n => gapPower α γ n y (w n) (v n)) atTop
      (𝓝 (x^(α*γ)-u^(α*γ))) := by
  have nx := ge_of_tendsto hw (Eventually.of_forall fun n => (w n).property)
  have nu := ge_of_tendsto hv (Eventually.of_forall fun n => (v n).property)
  rw [mul_comm α γ,Real.rpow_mul nx,Real.rpow_mul nu]
  exact ((cap_limit (α:=α) hw hg y).rpow_const (Or.inr ha.le)).sub
    ((cap_limit (α:=α) hv hg y).rpow_const (Or.inr ha.le))

theorem amplitude_limit {w v : ℕ → ℝ≥0}
    (hw : Tendsto (fun n => (w n:ℝ)) atTop (𝓝 x))
    (hv : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 u)) (ha : 0 < α) (hg : 0 < γ) (y : ℝ) :
    Tendsto (fun n => gapPower α γ n y (w n) (v n) ^ (1/α)) atTop
      (𝓝 ((x^(α*γ)-u^(α*γ))^(1/α))) :=
  (gap_limit hw hv ha hg y).rpow_const (Or.inr (by positivity))

end SHEUnified.L14Amplitude
end
#print axioms SHEUnified.L14Amplitude.gap_limit
#print axioms SHEUnified.L14Amplitude.amplitude_limit
