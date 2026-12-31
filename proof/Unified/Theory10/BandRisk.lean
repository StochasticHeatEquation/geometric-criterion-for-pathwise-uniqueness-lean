import Unified.Theory10.BandClock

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

def bandNoise (S : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (f : ℝ≥0 × ℝ → ℝ) :=
  markPart S U (Ioc δ M) (weighted c u f)

include hu hm in
omit m in
theorem clock_zero (a : Index) {g : ℕ → Ω → ℝ≥0 × ℝ → ℝ} {w : Ω → ℝ≥0 × ℝ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (he : Tendsto ε atTop (𝓝 0))
    (ω : Ω) (hg : ∀ n, Measurable (g n ω)) (hw : Measurable (w ω))
    (hs : MemLp (w ω) 2 (box S U))
    (hl : Tendsto (fun n => eLpNorm (g n ω - w ω) 2 (box S U)) atTop (𝓝 0)) :
    Tendsto (fun n => spent a (markPart S U (Ioc (ε n) M) (g n) -
      markPart S U (Ioc 0 M) w) ω S) atTop (𝓝 0) := by
  let W := fun p => markPart S U (Ioc 0 M) w (ω,p)
  have hw' : Measurable W :=
    (measurable_snd.snd.mul (hw.comp (measurable_fst.prodMk measurable_snd.fst))).indicator
      (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))
  have hi : (∫⁻ p, ‖W p‖ₑ ^ 2 ∂intensity a) ≠ ∞ := by
    have heq : (∫⁻ p, ‖W p‖ₑ ^ 2 ∂intensity a) =
        second a M * eLpNorm (w ω) 2 (box S U) ^ 2 := by
      rw [lp_sq hs.aestronglyMeasurable]
      exact factor_square (S := S) hu hm a (w ω) hw
    rw [heq]
    exact ENNReal.mul_ne_top (second_fin hm a) (ENNReal.pow_ne_top hs.eLpNorm_lt_top.ne)
  have ht := (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) hl)
    (Or.inr (second_fin hm a))).add (missing_zero a hw' hi he)
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => band_clock (S := S) (g := g n) (v₀ := w) hu hm a (hε n) ω (hg n) hw)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem local_risk_zero {G : ℕ → Ω × Point → ℝ} (a : Index)
    (hp : ∀ n, MarkedPredictable F (G n))
    (hs : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ k : ℕ → ℕ, ∀ᵐ ω ∂P, Tendsto (fun n => spent a (G (ns (k n))) ω S) atTop (𝓝 0)) :
    Tendsto (fun n => risk a P (G n) S) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hn => ?_
  obtain ⟨k,hk⟩ := hs ns hn
  refine ⟨k,?_⟩
  unfold risk
  have h0 : (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P) = 0 := by simp
  rw [← h0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun n => risk_meas (hp _) a S)
    (.of_forall fun _ => ae_of_all _ fun _ => min_le_left _ _) (by simp) ?_
  filter_upwards [hk] with ω hw
  simpa only [min_eq_right zero_le] using (tendsto_const_nhds (x := (1:ℝ≥0∞))).min hw

include hu hm hc in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem band_risk (a : Index) (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B)
    (hε : ∀ n, 0 ≤ ε n) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => risk a P (bandNoise S U (ε n) M c (H n) f -
      noiseTest S U M c u f) S) atTop (𝓝 0) := by
  apply local_risk_zero (F := F)
  · intro n
    exact Measurable.sub (part_pred hu measurableSet_Ioc (read_pred hc (hh.pred n) hf))
      (part_pred hu measurableSet_Ioc (read_pred hc hh.target hf))
  intro ns hn
  obtain ⟨k,hk,hl⟩ := weighted_subseq hc hS hh hf hB hn
  refine ⟨k,?_⟩
  have hs : Square P S univ u := hh.finite.mono fun _ h => h.mono_measure (box_mono hS _)
  filter_upwards [hl,backward_sq hc hh.target hs hf hB] with ω hw hi
  exact clock_zero hu hm a (ε := fun n => ε (ns (k n))) (g := fun n => weighted c (H (ns (k n))) f)
    (w := weighted c u f) (fun _ => hε _) (he.comp (hn.comp hk.tendsto_atTop)) ω
    (fun _ => weighted_meas hc (hh.pred _) hf ω) (weighted_meas hc hh.target hf ω) hi hw

end Unified.Theory10
