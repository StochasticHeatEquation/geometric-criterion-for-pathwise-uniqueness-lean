import Unified.Theory10.KilledRead
open MeasureTheory ProbabilityTheory Set Filter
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

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

include bm in
theorem mass_duality (h : S < T) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B)
    (μ : FiniteMeasure ℝ) :
    massRead (V.test W T φ) S μ = ∫ x, V.massFlow W μ ((T:ℝ) - S) x * φ x := by
  have ht := sub_pos.mpr (NNReal.coe_lt_coe.mpr h)
  have hm : Measurable (fun z : ℝ × ℝ => V.density W ((T:ℝ) - S,z.2) z.1) :=
    row_meas_comp _ (V.density_meas W) (measurable_const.prodMk measurable_snd) measurable_fst
  have hi : Integrable (fun z : ℝ × ℝ => V.density W ((T:ℝ) - S,z.2) z.1)
      (volume.prod μ.toMeasure) := by
    refine (HeatStart.product_integrable μ ht).mono hm.aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Real.norm_of_nonneg (V.density_nonneg W _ _),Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact (V.density_le W ((T:ℝ)-S,z.2) z.1).trans_eq (by dsimp; rw [← neg_sub z.1 z.2,heatKernel_neg])
  have h' := hi.mul_bdd (hφ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => hB p.1)
  simp only [massFlow,← integral_mul_const]
  rw [integral_integral_swap (f := fun x y => V.density W ((T:ℝ) - S,y) x * φ x) h']
  apply integral_congr_ae
  filter_upwards with y
  exact V.test_density W bm (p := (S,y)) h φ

include bm in
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem source_duality {q : Ω × ℝ≥0 × ℝ → ℝ} (hS : S ≤ T) (hq : Density F P T q)
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∀ᵐ ω ∂P, Integrable (fun x => V.source W q ω (S,x) * φ x) ∧
      sourceRead S (V.test W S φ) q ω = ∫ x, V.source W q ω (S,x) * φ x := by
  filter_upwards [source_product hS hq] with ω hw
  have hm : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ => V.density W (lag z.1 S) z.2) := by
    have hh : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ => (lag z.1 S,z.2)) := by
      unfold lag
      fun_prop
    exact row_meas_comp _ (V.density_meas W) hh.fst hh.snd
  have hi : Integrable (fun z : (ℝ≥0 × ℝ) × ℝ =>
      q (ω,z.1) * V.density W (lag z.1 S) z.2) ((box S univ).prod volume) := by
    refine hw.mono (((hq.meas.comp (measurable_const.prodMk measurable_fst)).mul hm).aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [norm_mul,Real.norm_of_nonneg (V.density_nonneg W _ _),
      Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (V.density_le W _ _) (norm_nonneg _)
  have h' := hi.mul_bdd (hφ.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => hB z.2)
  simp only [source,Real.toNNReal_coe,← integral_mul_const]
  refine ⟨h'.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f := fun (z : ℝ≥0 × ℝ) x =>
    q (ω,z) * V.density W (lag z S) x * φ x) h']
  apply integral_congr_ae
  filter_upwards [box_strict S] with p hp
  simp only [V.test_density W bm hp,mul_assoc,integral_const_mul]

theorem zero_lag (S : ℝ≥0) (φ : ℝ → ℝ) (μ : FiniteMeasure ℝ)
    (hs : ∀ᵐ y ∂μ.toMeasure, y ∈ V.V) :
    massRead (V.test W S φ) S μ = ∫ y, φ y ∂μ.toMeasure := by
  apply integral_congr_ae
  filter_upwards [hs] with y hy
  simp [test,hy]

include bm in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem stopped_duality {n : ℕ} (I : Inserts F n) (S : ℝ≥0)
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) (ω : Ω)
    (hs : ∀ i, I.time i ω = (S : WithTop ℝ≥0) → ∀ᵐ y ∂(I.mass i ω).toMeasure, y ∈ V.V) :
    impulseRead S I (impulseTest (V.test W S φ)) ω =
      (∑ i, if I.time i ω < (S : WithTop ℝ≥0) then
        ∫ x, V.impulse W (I.time i ω) (I.mass i ω) (S,x) * φ x else 0) +
      ∑ i, if I.time i ω = (S : WithTop ℝ≥0) then ∫ y, φ y ∂(I.mass i ω).toMeasure else 0 := by
  rw [impulse_split]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    split
    · next hi =>
        have he : (I.time i ω).untopA < S := by
          rw [← WithTop.coe_lt_coe,WithTop.untopA_eq_untop (ne_of_lt (hi.trans (WithTop.coe_lt_top S))),
            WithTop.coe_untop]
          exact hi
        exact V.mass_duality W bm he hφ hB _
    exact rfl
  apply Finset.sum_congr rfl
  intro i _
  split
  · next hi =>
      have ht : (S : WithTop ℝ≥0).untopA = S :=
        WithTop.untopA_eq_untop (show (S : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)
      exact (congrArg (fun t => massRead (V.test W S φ) t (I.mass i ω)) ht).trans
        (V.zero_lag W S φ _ (hs i hi))
  exact rfl

end Window
end Unified.Theory10
