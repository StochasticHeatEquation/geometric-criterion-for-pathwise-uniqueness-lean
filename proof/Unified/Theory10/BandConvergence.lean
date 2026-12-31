import Unified.Theory10.BandRisk

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}

omit [F.IsRightContinuous] in
/-- The bound is on the whole integral process up to the deterministic
horizon, with no removal of a jump that crosses a localization level. -/
theorem risk_max {v : ℕ → Ω × Point → ℝ}
    (hi : ∀ n, Compensated D (v n) (J n))
    (hr : Tendsto (fun n => risk a P (v n) S) atTop (𝓝 0))
    {b : ℝ} (he : 0 < b) :
    Tendsto (fun n => P {ω | ∃ t ≤ S, b < |J n t ω|}) atTop (𝓝 0) := by
  have hp := (ENNReal.ofReal_pos.mpr (half_pos (half_pos he))).ne'
  have ht := hr.add ((ENNReal.Tendsto.div_const hr (Or.inr (pow_ne_zero 2 hp))).add
    (ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul hr
      (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞))) (Or.inr hp)))
  simp only [ENNReal.zero_div,mul_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    fun n => (hi n).isIntegral.risk_bound (hi n).predictable S he

include hu hm hc in
theorem band_jump_limit (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B)
    (hε : ∀ n, 0 ≤ ε n) (he : Tendsto ε atTop (𝓝 0))
    (hn : ∀ n, Compensated D (bandNoise S U (ε n) M c (H n) f) (J n))
    (h : Compensated D (noiseTest S U M c u f) J₀) :
    TendstoInMeasure P (fun n => J n S) atTop (J₀ S) := by
  rw [tendstoInMeasure_iff_dist]
  intro b hb
  have ht := risk_max D (fun n => (hn n).sub h)
    (band_risk hu hm hc a hS hh hf hB hε he) (half_pos hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hw
  refine ⟨S,le_rfl,(half_lt_self hb).trans_le ?_⟩
  simpa only [mem_ofPred_eq,Real.dist_eq,Pi.sub_apply] using hw

theorem box_mean_limit {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : ℕ → α → ℝ} {w : α → ℝ}
    (hg : ∀ n, MemLp (g n) 2 μ)
    (hd : Tendsto (fun n => eLpNorm (g n - w) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p, g n p ∂μ) atTop (𝓝 (∫ p, w p ∂μ)) := by
  apply tendsto_integral_of_L1' w (Eventually.of_forall fun n => (hg n).integrable one_le_two)
  have hfin : μ univ ^ (1 / 2 : ℝ) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne
  have ht := ENNReal.Tendsto.mul_const hd (Or.inr hfin)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  have hi := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ) (f := g n - w)
    one_le_two zero_lt_one
  rw [ENNReal.toReal_one,ENNReal.toReal_ofNat,show (1:ℝ)/1-1/2=1/2 by norm_num] at hi
  exact hi

def tailRead (a : Index) (S : ℝ≥0) (U : Set ℝ) (M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (f : ℝ≥0 × ℝ → ℝ) :=
  tailDrift a S U M (weighted c u f)

include hu hb hc in
omit [F.IsRightContinuous] [F.IsComplete P] in
theorem tail_read_limit (a : Index) (M : ℝ) (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) :
    TendstoInMeasure P (fun n => tailRead a S U M c (H n) f) atTop
      (tailRead a S U M c u f) := by
  have hfin : IsFiniteMeasure (box S U) := finite_box hb S
  have hmeas (n : ℕ) : Measurable (tailRead a S U M c (H n) f) :=
    (drift_read_meas (backward_pred hc (hh.pred n) hf) a S M hu).mono (F.le S) le_rfl
  refine (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hmeas n).aestronglyMeasurable)).mpr ?_
  intro ns hn
  obtain ⟨k,hk,hl⟩ := weighted_subseq hc hS hh hf hB hn.tendsto_atTop
  refine ⟨k,hk,?_⟩
  have hs (n : ℕ) : Square P S univ (H n) :=
    (hh.sq n).mono fun _ h => h.mono_measure (box_mono hS _)
  have hi (n : ℕ) := backward_sq hc (hh.pred n) (hs n) hf hB
  filter_upwards [hl,ae_all_iff.mpr hi] with ω hw he
  exact (box_mean_limit (μ := box S U) (w := weighted c u f ω)
    (g := fun n => weighted c (H (ns (k n))) f ω) (fun n => he _) hw).const_mul
      (∫ z in Ioi M, z ∂marks a)

end Unified.Theory10
