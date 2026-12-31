import Unified.BridgeGate
import Unified.BridgeSplit
import Unified.BridgeEquality
import Unified.StableEquation
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

namespace MarkedPRM
variable (D : MarkedPRM a P F)

theorem value_bound (h : SimpleWindow a F g) (T : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < |D.value g t ω|} ≤ risk a P g T +
      (risk a P g T / (ENNReal.ofReal (ε/2))^2 + (2 * risk a P g T) / ENNReal.ofReal (ε/2)) := by
  refine (D.gate_bound h T ε).trans (add_le_add le_rfl ?_)
  have hm := risk_gate h P T
  exact (D.raw_split (h.gated T) T he).trans (add_le_add (ENNReal.div_le_div_right hm _)
    (ENNReal.div_le_div_right (mul_le_mul_right hm 2) _))

variable {u v : ℕ → Ω × Point → ℝ}

theorem value_cross (hg : LocalCost a P g) (hu : Approx a F g u) (hv : Approx a F g v)
    (T : ℝ≥0) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun nm : ℕ × ℕ =>
      P {ω | ∃ t ≤ T, ε < |D.value (u nm.1) t ω - D.value (v nm.2) t ω|}) atTop (𝓝 0) := by
  have hr := risk_tendsto hg hu hv T
  have hp := (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  have hupp := hr.add ((ENNReal.Tendsto.div_const hr (Or.inr (pow_ne_zero 2 hp))).add
    (ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul hr
      (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞))) (Or.inr hp)))
  simp only [ENNReal.zero_div,mul_zero,add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp (fun _ => bot_le) ?_
  intro nm
  refine le_trans (measure_mono_ae ?_) (D.value_bound ((hu.finite nm.1).sub (hv.finite nm.2)) T he)
  filter_upwards [D.value_sub (hu.finite nm.1) (hv.finite nm.2)] with ω hw
  rintro ⟨t,ht,hε⟩
  exact ⟨t,ht,by rw [hw]; exact hε⟩

def Converges (u : ℕ → Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |D.value (u n) t ω - I t ω|}) atTop (𝓝 0)

theorem canonical_iff (g : Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ) :
    D.Converges (trunc (exhaustion a) Nat.cast g) I ↔
      IsIntegral D (fun ω p => g (ω,p)) I := by
  unfold Converges IsIntegral
  simp_rw [D.canonical_eq]

theorem approx_iff (hg : LocalCost a P g) (h : MarkedPredictable F g)
    (hu : Approx a F g u) (I : ℝ≥0 → Ω → ℝ) :
    D.Converges u I ↔ IsIntegral D (fun ω p => g (ω,p)) I := by
  rw [← D.canonical_iff g]
  exact ⟨ucp_transfer (D.value_cross hg (canonical h a) hu),
    ucp_transfer (D.value_cross hg hu (canonical h a))⟩

theorem exists_integral [F.IsComplete P] (hg : LocalCost a P g) (h : MarkedPredictable F g) :
    ∃ I : ℝ≥0 → Ω → ℝ, Adapted F I ∧ Measurable (Function.uncurry I) ∧
      (∀ ω, IsCadlag (fun t => I t ω)) ∧ IsIntegral D (fun ω p => g (ω,p)) I ∧
      ∀ u, Approx a F g u → D.Converges u I := by
  have hu := canonical h a
  obtain ⟨I,ha,hm,hc,hi⟩ := Unified.BridgeLimit.exists_limit
    (fun n => D.value_adapted (hu.finite n)) (fun n => D.value_cadlag (hu.finite n))
    (D.value_cross hg hu hu)
  have hx := (D.canonical_iff g I).mp hi
  exact ⟨I,ha,hm,hc,hx,fun _ k => (D.approx_iff hg h k I).mpr hx⟩
end MarkedPRM
end Unified.Stable
