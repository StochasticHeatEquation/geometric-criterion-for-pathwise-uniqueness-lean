import Unified.Local16.SharpWeightedPhysicalKernel14
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace SHEG14.SharpWeighted
open Unified Unified.Theory15.AfterCut Unified.Local16.Window05
variable {s δ : ℝ≥0} {D a γ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

def segmentG (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D) (c : Scheme a) (γ : ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (τ : Ω → ℝ≥0) (v : ℝ≥0) (ω : Ω) (z : ℝ) : E 0 δ :=
  if 0 < v ∧ v ≤ τ ω then
    (exactWeight D (v,z) * (amplitude (zoom hs γ c) γ (field u r s a γ) v ω z : ℝ) /
      initial X r s a γ D ω) • kernelC r hs hD (k a γ) v z
  else 0

def restoreH (r s δ : ℝ≥0) (a : ℝ) (G : ℝ≥0 → Ω → ℝ → E 0 δ)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) : E 0 δ :=
  if t ∈ Ioc r (time r s δ) then ((s:ℝ)^(ν a))⁻¹ • G ((t-r)/s) ω (back s y) else 0

theorem restoreH_eq (ha : 0 < a) (hg : γ < 1) (r : ℝ≥0) (hs : 0 < s)
    (hD : 31+(δ:ℝ) ≤ D) (c : Scheme a) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (τ : Ω → ℝ≥0) :
    restoreH r s δ a (segmentG r hs hD c γ X u τ) =
      mappedStop (physicalOp r hs hD (k a γ)) r (time r s δ)
        (fun ω => time r s (τ ω)) (fun ω => (initial X r s a γ D ω)⁻¹)
        (H r (time r s δ) (amplitude c γ u)) := by
  funext t ω y
  by_cases ht : t ∈ Ioc r (time r s δ)
  · obtain ⟨v,rfl⟩ := covered hs ht.1.le
    have hv : 0 < v := by
      apply (time_strict r hs).lt_iff_lt.mp
      simpa only [time_zero] using ht.1
    have hd : v ≤ δ := (time_strict r hs).le_iff_le.mp ht.2
    have hback : (time r s v-r)/s = v := by rw [time,add_tsub_cancel_left,mul_div_cancel_left₀ _ hs.ne']
    have hy : space s (back s y) = y := mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hs).ne'
    have hpos : 0 < time r s v := bot_le.trans_lt ht.1
    by_cases hτ : v ≤ τ ω
    · have hτ' : time r s v ≤ time r s (τ ω) := (time_strict r hs).monotone hτ
      rw [restoreH,if_pos ht,hback,segmentG,if_pos ⟨hv,hτ⟩,kernelC,if_pos hd,
        mappedStop,if_pos ⟨hpos,hτ'⟩,normalizedInput,if_pos ht,H,map_smul,map_smul,hy,
        zoom_amplitude hs c γ u,hy]
      simp only [smul_smul]
      congr 1
      have hw : 0 < exactWeight D (v,back s y) :=
        heatKernel_pos (by linarith [show (v:ℝ) ≤ δ from hd]) _
      have hB : 0 < initial X r s a γ D ω := zero_lt_one.trans_le (initial_ge X r s a γ D ω)
      have hpow : 0 < (s:ℝ)^(ν a) := Real.rpow_pos_of_pos hs _
      have hsk : 0 < scale s (k a γ) := scale_pos hs _
      rw [← mul_assoc]
      calc
        ((s:ℝ)^(ν a))⁻¹ *
            (exactWeight D (v, back s y) *
              ((scale s (k a γ))^γ * (amplitude c γ u (time r s v) ω y : ℝ)) /
              initial X r s a γ D ω) *
            (Real.sqrt (s:ℝ)/(scale s (k a γ)*exactWeight D (v,back s y))) =
          (Real.sqrt (s:ℝ)*(scale s (k a γ))^γ/(s:ℝ)^(ν a))/scale s (k a γ) *
            ((initial X r s a γ D ω)⁻¹ * (amplitude c γ u (time r s v) ω y : ℝ)) := by
              field_simp [hw.ne',hB.ne',hpow.ne',hsk.ne'] <;> ring
        _ = _ := by rw [balance_scale ha hg hs,div_self hsk.ne',one_mul]
    · have hτ' : ¬ time r s v ≤ time r s (τ ω) :=
        fun h => hτ ((time_strict r hs).le_iff_le.mp h)
      simp [restoreH,ht,hback,segmentG,hτ,mappedStop,hτ']
  · by_cases hσ : 0 < t ∧ t ≤ time r s (τ ω)
    · simp [restoreH,ht,mappedStop,hσ,normalizedInput]
    · simp [restoreH,ht,mappedStop,hσ]

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.restoreH_eq
