import Unified.BiasedShift.Probability

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
namespace Unified.BiasedShift
open Unified.Local16 Window05 ClockRoot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α γ D : ℝ} {r s δ : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
  {μ : FiniteMeasure ℝ} {c : Scheme α} {d : Driver P F α}

theorem start_mass_difference (μ : FiniteMeasure ℝ) (π : ProbabilityMeasure ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ((μ+m.toNNReal • π.toFiniteMeasure).mass:ℝ)-(μ.mass:ℝ)=m := by
  have he : (((μ+m.toNNReal • π.toFiniteMeasure).mass:ℝ≥0):ℝ≥0∞) =
      (μ.mass:ℝ≥0∞)+(m.toNNReal:ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_smul,add_apply,
      smul_apply,← FiniteMeasure.ennreal_mass,← FiniteMeasure.ennreal_mass,π.mass_toFiniteMeasure]
    simp
  have he' : ((μ+m.toNNReal • π.toFiniteMeasure).mass:ℝ≥0)=μ.mass+m.toNNReal := by
    exact ENNReal.coe_injective (by simpa using he)
  rw [he',NNReal.coe_add,Real.coe_toNNReal _ hm]
  ring

theorem relativeScheme_regularized (h : Range α γ) {ξ : ℝ} (hξ : 0 < ξ) {A : Set ℝ}
    (hord : OrdConnected A) (hbounded : α < 2 → Bornology.IsBounded A) (hwhite : α = 2 → A = univ) :
    relativeScheme (.regularized ξ hξ A hord hbounded hwhite) γ X Y u v t ω y =
      Unified.Local16.relative A ξ γ X Y u v ω t y := by
  have ha (f : Paths.Field Ω) :
      (amplitude (.regularized ξ hξ A hord hbounded hwhite) γ f t ω y : ℝ) = Unified.Couple.shifted A ξ γ y (f t ω y) := by
    unfold SHEClosed.Actual.amplitude Unified.Couple.shifted
    by_cases hy : y ∈ A
    · simp only [hy,if_true,indicator_of_mem, max_eq_right (NNReal.coe_nonneg _)]
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (NNReal.coe_nonneg _)) (g_pos h).le))]
    · simp [hy]
  unfold relativeScheme Unified.Local16.relative Unified.Local16.regularGap
  rw [ha u,ha v]

theorem relative_clock_add (R : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) {t T : ℝ≥0} (ht : t ≤ T) :
    Unified.Tail.clock α 0 T R ω = Unified.Tail.clock α 0 t R ω + Unified.Tail.clock α t T R ω := by
  unfold Unified.Tail.clock
  simp only [NNReal.coe_zero]
  have hd : Disjoint (Ioc (0:ℝ) (t:ℝ)) (Ioc (t:ℝ) (T:ℝ)) :=
    disjoint_left.mpr (fun q hq hq' => hq'.1.not_ge hq.2)
  rw [← Ioc_union_Ioc_eq_Ioc t.val_nonneg (NNReal.coe_le_coe.mpr ht)]
  exact lintegral_union (μ:=volume) (f:=fun s : ℝ => ∫⁻ y : ℝ, ‖R s.toNNReal ω y‖ₑ ^ α) measurableSet_Ioc hd

theorem relative_clock_diff_real (R : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) {t T : ℝ≥0} (ht : t ≤ T)
    (hfin : Unified.Tail.clock α 0 T R ω ≠ ∞) :
    (Unified.Tail.clock α t T R ω).toReal =
      (Unified.Tail.clock α 0 T R ω).toReal - (Unified.Tail.clock α 0 t R ω).toReal := by
  have he := relative_clock_add R ω ht (α:=α)
  have hfin1 : Unified.Tail.clock α 0 t R ω ≠ ∞ := ne_top_of_le_ne_top hfin (he ▸ le_add_right le_rfl)
  have hfin2 : Unified.Tail.clock α t T R ω ≠ ∞ := ne_top_of_le_ne_top hfin (he ▸ le_add_left le_rfl)
  rw [he,ENNReal.toReal_add hfin1 hfin2]
  ring

def rawMax (X : Paths.Process Ω) (r s δ : ℝ≥0) (α γ D : ℝ) (ω : Ω) :=
  ⨆ q : Icc (0:ℝ≥0) δ, ENNReal.ofReal |B X r s α γ D q.val ω - B X r s α γ D 0 ω|

theorem normalizedMax_eq (ω : Ω) :
    normalizedMax X r s δ α γ D ω = rawMax X r s δ α γ D ω / ENNReal.ofReal (initial X r s α γ D ω) := by
  unfold normalizedMax rawMax
  rw [ENNReal.iSup_div]
  congr 1
  funext q
  unfold normalizedInc
  have hb : 0 < initial X r s α γ D ω := zero_lt_one.trans_le (initial_ge _ _ _ _ _ _ _)
  rw [abs_div,abs_of_pos hb,ENNReal.ofReal_div_of_pos hb]

theorem biased_shift_probability_increment (h : Range α γ) (π : ProbabilityMeasure ℝ)
    {m : ℝ} (hm : 0 < m)
    (hx : SchemePath d c γ (μ+m.toNNReal • π.toFiniteMeasure) Y v)
    (hy : SchemePath d c γ μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : CompensatedTail d (Bias.law P (ratio Y X m) 2) (relativeScheme c γ Y X v u) C)
    (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hT : time r s δ ≤ 2)
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34) {F₀ : ℝ} (hF : 1 ≤ F₀) :
    let Q := Bias.law P (ratio Y X m) 2
    let R := relativeScheme c γ Y X v u
    Q[(failure X r s δ α γ D F₀ R).indicator (1:Ω → ℝ) | F r] ≤ᵐ[Q]
      (fun _ => resultC α γ C*(δ:ℝ)^(cPrime α γ)*F₀^(-cPrime α γ)) :=
  biased_shift_conditional_probability h hx hy ho hm (start_mass_difference μ π hm.le) hC hTail hs hδ hδ' hT hD hD' hF

#print axioms biased_shift_probability_increment
#print axioms relativeScheme_regularized
#print axioms relative_clock_diff_real
#print axioms normalizedMax_eq
end Unified.BiasedShift
