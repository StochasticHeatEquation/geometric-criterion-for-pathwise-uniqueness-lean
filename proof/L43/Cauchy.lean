import L43.Path

/-! Mean-square convergence to one chosen predictable field. A solution
of a band needs only the pathwise L² property in its definition. Its
expectation bound follows from stopped uniqueness and Picard. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing
variable [F.IsComplete P] [F.IsRightContinuous] {δ η : ℝ} {g : ScalarField Ω}


include hu hb hm hc in
theorem solves_finite (hA : RestrictsHeat A) (hd : 0 ≤ δ)
    (hp : PredictableField F g) (hf : energy P T 0 g ≠ ∞)
    (hg : ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] G ω)
    (hx : Solves D A T U δ M c u G) : energy P T 0 u ≠ ∞ := by
  obtain ⟨y,hy,hfin⟩ := picard D hu hb hm A hc hA hd hp hf hg
  have hs : IsStoppingTime F (fun _ => (T : WithTop ℝ≥0)) := isStoppingTime_const F T
  have he := stopped_locality D hu hb hm A hc hd hs hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2 hy.2.2
    (ae_of_all _ fun _ => ae_of_all _ fun _ _ => rfl)
  rw [energy_power hx.1]
  rw [energy_power hy.1] at hfin
  refine (show (∫⁻ ω, power T univ u ω ∂P) = ∫⁻ ω, power T univ y ω ∂P from ?_).trans_ne hfin
  apply lintegral_congr_ae
  filter_upwards [he] with ω hw
  apply lintegral_congr_ae
  filter_upwards [hw,box_bound T] with q hq hT
  simp only [vecTest,hq (WithTop.coe_le_coe.mpr hT)]

include hu hb hm hc in
theorem killed_band_cauchy (hε : ∀ j, 0 < ε j) (hd : ∀ j, ε j ≤ M)
    (he : Tendsto ε atTop (𝓝 0)) (hx : ∀ j, Solves D A T U (ε j) M c (H j) G)
    (hy : Solves D A T U 0 M c v G)
    (hf : ∀ j, energy P T 0 (H j) ≠ ∞) (hg : energy P T 0 v ≠ ∞)
    (hη : 0 < η) (hr : noiseRate (capCost a M T U).toNNReal L η ≤ 1/2) :
    let E := fun j => 2 * (ENNReal.ofReal (noiseRate (second a (ε j)).toNNReal L η) *
      normη P T η v)
    (∀ i j, normη P T η (H i - H j) ≤ E i + E j) ∧
      Tendsto (fun p : ℕ × ℕ => energy P T η (H p.1 - H p.2)) atTop (𝓝 0) := by
  intro E
  have h (i j : ℕ) : normη P T η (H i - H j) ≤ E i + E j := by
    have hn := norm_add (P := P) (sub_pred (hx i).1 hy.1)
      (show PredictableField F (-(H j - v)) from Measurable.neg (sub_pred (hx j).1 hy.1)) T η
    rw [show H i - v + -(H j - v) = H i - H j by abel,norm_neg] at hn
    exact hn.trans (add_le_add
      (stability D hu hb hm A hc (hε i) (hd i) hη hr (hx i) hy (hf i) hg)
      (stability D hu hb hm A hc (hε j) (hd j) hη hr (hx j) hy (hf j) hg))
  have hs := ENNReal.Tendsto.mul_const (rate_zero hm a L η hd he)
    (Or.inr (show normη P T η v ≠ ∞ from ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) (ne_top_of_le_ne_top hg (energy_upper v hη))))
  have ht : Tendsto E atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul (a := 2) hs (Or.inr (by norm_num))
    rw [zero_mul,mul_zero] at h0
    exact h0
  have hh : Tendsto (fun p : ℕ × ℕ => (E p.1 + E p.2)^2) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa only [Function.comp_def,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ENNReal.Tendsto.pow (n := 2) ((ht.comp tendsto_fst).add (ht.comp tendsto_snd))
  refine ⟨h,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) ?_⟩
  intro p
  dsimp only
  rw [← norm_square]
  exact pow_le_pow_left₀ zero_le (h _ _) _

include hu hb hm hc in
theorem killed_predictable_limit (hA : RestrictsHeat A)
    (hp : PredictableField F g) (hf : energy P T 0 g ≠ ∞)
    (hg : ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] G ω) :
    ∃ v, Capped D A T U M c v G ∧ energy P T 0 v ≠ ∞ ∧
      ∀ (ε : ℕ → ℝ) (H : ℕ → ScalarField Ω),
        (∀ j, 0 < ε j) → (∀ j, ε j ≤ M) → Tendsto ε atTop (𝓝 0) →
        (∀ j, Solves D A T U (ε j) M c (H j) G) →
        (Tendsto (fun j => energy P T 0 (H j - v)) atTop (𝓝 0) ∧ FieldLimit F P T H v) ∧
        ∃ η : ℝ, 0 < η ∧
          Tendsto (fun p : ℕ × ℕ => energy P T η (H p.1 - H p.2)) atTop (𝓝 0) := by
  obtain ⟨v,hv,hfin⟩ := picard D hu hb hm A hc hA (le_refl 0) hp hf hg
  refine ⟨v,hv,hfin,?_⟩
  intro ε H hε hd he hx
  have hs := fun j => solves_finite D hu hb hm A hc hA (hε j).le hp hf hg (hx j)
  obtain ⟨η,hη,hr⟩ := half_rate (capCost a M T U).toNNReal L
  exact ⟨killed_band_square_limit D hu hb hm A hc hε hd he hx hv hs hfin,η,hη,
    (killed_band_cauchy D hu hb hm A hc hε hd he hx hv hs hfin hη hr).2⟩

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.killed_band_cauchy
#print axioms Unified.Theory11.BandClosure.killed_predictable_limit
