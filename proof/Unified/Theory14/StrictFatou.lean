import Unified.Theory14.StrictSeparation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*} {Γ : Ω → Set ℝ}

variable {J : Type*} [Fintype J] {U : J → Set ℝ}

theorem count_sum (Γ : Ω → Set ℝ) (U : J → Set ℝ) :
    (fun ω => (hitCount Γ U ω : ℝ)) =
      fun ω => ∑ j, (cellHit Γ (U j)).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  funext ω
  simp only [hitCount,hitIndices,indicator,Finset.sum_boole]

variable [m : MeasurableSpace Ω] {P : Measure Ω}

theorem count_measurable (hm : ∀ j, MeasurableSet (cellHit Γ (U j))) :
    Measurable (fun ω => (hitCount Γ U ω : ℝ)) := by
  rw [count_sum]
  exact Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hm j)

variable [IsFiniteMeasure P]

theorem count_integrable (hm : ∀ j, MeasurableSet (cellHit Γ (U j))) :
    Integrable (fun ω => (hitCount Γ U ω : ℝ)) P := by
  rw [count_sum]
  exact integrable_finsetSum _ fun j _ => (integrable_const _).indicator (hm j)

/-- Linearity, including for overlapping or repeated intervals. -/
theorem expectation_eq (hm : ∀ j, MeasurableSet (cellHit Γ (U j))) :
    (∫ ω, (hitCount Γ U ω : ℝ) ∂P) = ∑ j, P.real (cellHit Γ (U j)) := by
  rw [count_sum,integral_finsetSum _ (fun j _ => (integrable_const _).indicator (hm j))]
  exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hm j)

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {I : (n : ℕ) → ι n → Set ℝ}

/-- Fatou forces the liminf of the counts to be finite almost surely
under a uniform real expectation bound. -/
theorem finite_liminf (hm : ∀ n j, MeasurableSet (cellHit Γ (I n j))) {K : ℝ}
    (hb : ∀ n, (∫ ω, (hitCount Γ (I n) ω : ℝ) ∂P) ≤ K) :
    ∀ᵐ ω ∂P, liminf (fun n => ENNReal.ofReal (hitCount Γ (I n) ω)) atTop < ∞ := by
  let Z (n : ℕ) (ω : Ω) := ENNReal.ofReal (hitCount Γ (I n) ω)
  have hz (n) : Measurable (Z n) := (count_measurable (hm n)).ennreal_ofReal
  have hle (n) : (∫⁻ ω, Z n ω ∂P) ≤ ENNReal.ofReal K := by
    have h := ENNReal.ofReal_le_ofReal (hb n)
    rw [ofReal_integral_eq_lintegral_ofReal (count_integrable (hm n))
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)] at h
    exact h
  have hfin := (lintegral_liminf_le (μ := P) (u := atTop) hz).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hle).frequently)
  exact ae_lt_top (Measurable.liminf hz) (hfin.trans_lt ENNReal.ofReal_lt_top).ne

/-- A positive-probability event with infinitely many interior points
precludes any uniform bound for the expected number of hit cells. -/
theorem fatou_cover_contradiction
    (covers : ∀ n, Icc (-2) 2 ⊆ ⋃ j, I n j)
    (shrinks : Tendsto (fun n => mesh (I n)) atTop (𝓝 0))
    (hm : ∀ n j, MeasurableSet (cellHit Γ (I n j)))
    {H : Set Ω} (hp : 0 < P H)
    (hi : ∀ᵐ ω ∂P, ω ∈ H → (Γ ω ∩ Ioo (-2) 2).Infinite)
    {K : ℝ} (bound : ∀ n, (∫ ω, (hitCount Γ (I n) ω : ℝ) ∂P) ≤ K) : False := by
  have hz : ∀ᵐ ω ∂P, ω ∉ H := by
    filter_upwards [finite_liminf hm bound,hi] with ω hw h hω
    have ht := hitCount_tendsto covers shrinks (h hω)
    have ht' : Tendsto (fun n => ENNReal.ofReal (hitCount Γ (I n) ω)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
    exact hw.ne ht'.liminf_eq
  exact hp.ne' (by simpa using ae_iff.mp hz)

end Unified.Theory14.StrictVisits
