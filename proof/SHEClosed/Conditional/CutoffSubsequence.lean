module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Probability steps of `recovered-total-mass-proof.tex`,
18fb9f052e99a61acfba9a4222d2652071663594. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace SHEClosed.Conditional

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A single extraction for every compact time interval. No measurability
of the supremum over the interval is needed for this step. -/
public theorem cutoff_subsequence (P : Measure Ω) (Y : ℕ → Ω → ℝ≥0 → ℝ) (M : Ω → ℝ≥0 → ℝ)
    (hp : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto
      (fun n => P {ω | ∃ t ≤ T, ε ≤ dist (Y n ω t) (M ω t)}) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∀ t ≤ T, dist (Y (k n) ω t) (M ω t) < ε := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let B (n j : ℕ) := {ω | ∃ t ≤ (n : ℝ≥0), r n ≤ dist (Y j ω t) (M ω t)}
  have pick (n : ℕ) : ∃ j ≥ n, P (B n j) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    have h : Tendsto (fun j => P (B n j)) atTop (𝓝 0) :=
      hp n (r n) (by unfold r; positivity)
    exact ((eventually_ge_atTop n).and (h.eventually_le_const (pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num))))).exists
  choose k hk hB using pick
  have hf : (∑' n, P (B n (k n))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun n => hB n))
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨k, tendsto_atTop_mono hk tendsto_id, ?_⟩
  filter_upwards [ae_eventually_notMem (s := fun n => B n (k n)) hf] with ω hω
  intro T ε hε
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hω, hr.eventually_le_const hε,
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (eventually_ge_atTop T)]
    with n hn he ht
  exact fun t h => lt_of_not_ge fun h' => hn ⟨t, h.trans ht, he.trans h'⟩

private lemma small_tail {P : Measure Ω} [IsFiniteMeasure P] {D : ℕ → Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (D n) P)
    (hd : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun n => P {ω | δ ≤ D n ω}) atTop (𝓝 0) := by
  have h := tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_of_tendsto_ae (g := fun _ => 0) hm hd) δ hδ
  simp only [sub_zero, Real.norm_eq_abs] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => measure_mono fun ω hω =>
      le_trans (show δ ≤ D n ω from hω) (le_abs_self _))

/-- Fix a horizon. D bounds the initial and drift errors, A is the
clock norm and N is the difference of the noise terms. The assumed tail
is the estimate after stopping at clock level η^α. -/
public theorem cutoff_in_probability (P : Measure Ω) [IsFiniteMeasure P]
    (Y : ℕ → Ω → ℝ≥0 → ℝ) (M : Ω → ℝ≥0 → ℝ) (T : ℝ≥0)
    (D A : ℕ → Ω → ℝ) (N : ℕ → Ω → ℝ≥0 → ℝ) (C : ℝ)
    (hmD : ∀ n, AEStronglyMeasurable (D n) P)
    (hmA : ∀ n, AEStronglyMeasurable (A n) P)
    (hd : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 0))
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, dist (Y n ω t) (M ω t) ≤ D n ω + |N n ω t|)
    (tail : ∀ (n : ℕ) (δ η : ℝ), 0 < δ → 0 < η →
      P {ω | ∃ t ≤ T, δ < |N n ω t|} ≤ P {ω | η ≤ A n ω} + ENNReal.ofReal (C * η / δ)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => P {ω | ∃ t ≤ T, ε ≤ dist (Y n ω t) (M ω t)}) atTop (𝓝 0) := by
  intro ε hε
  let δ := ε / 2
  have hδ := half_pos hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (C * η / δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := C)).mul
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds) |>.div_const δ)
  obtain ⟨η, hη, hηb⟩ := ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and (hlim.eventually_lt_const hb)).exists
  have hsum := (small_tail hmD hd hδ).add ((small_tail hmA ha hη).add
    (tendsto_const_nhds (x := ENNReal.ofReal (C * η / δ))))
  rw [zero_add, zero_add] at hsum
  filter_upwards [hsum.eventually_le_const hηb] with n hn
  refine le_trans ?_ hn
  refine le_trans ?_ (add_le_add le_rfl (tail n δ η hδ hη))
  refine le_trans ?_ (measure_union_le _ _)
  apply measure_mono_ae
  filter_upwards [herr n] with ω hω
  rintro ⟨t, ht, he⟩
  by_cases h : δ ≤ D n ω
  · exact Or.inl h
  exact Or.inr ⟨t, ht, by unfold δ at *; linarith [hω t ht]⟩

end SHEClosed.Conditional
