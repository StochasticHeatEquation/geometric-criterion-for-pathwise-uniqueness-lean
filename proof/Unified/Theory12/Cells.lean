import Unified.Theory12.Limit
import SheTheorem.HeatKernel

noncomputable section
open MeasureTheory Filter Real Topology SheTheorem
namespace Unified.Theory12

def tile (n : ℕ) (j : ℤ) := Set.Ico ((j:ℝ)/n) (((j:ℝ)+1)/n)

theorem tile_iff {n : ℕ} (hn : 0 < n) (x : ℝ) (j : ℤ) :
    x ∈ tile n j ↔ cell n x = j := by
  have hp : (0:ℝ) < n := by positivity
  rw [tile, Set.mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp, cell, Int.floor_eq_iff, mul_comm x]

theorem tile_cover {n : ℕ} (hn : 0 < n) : (⋃ j, tile n j) = Set.univ := by
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨cell n x, (tile_iff hn x _).mpr rfl⟩

theorem tile_disjoint {n : ℕ} (hn : 0 < n) :
    Pairwise (Function.onFun Disjoint (tile n)) := by
  intro i j h
  exact Set.disjoint_left.mpr fun x hi hj =>
    h (((tile_iff hn _ _).mp hi).symm.trans ((tile_iff hn _ _).mp hj))

theorem tile_length {n : ℕ} (hn : 0 < n) (j : ℤ) :
    volume.real (tile n j) = 1/(n:ℝ) := by
  rw [tile, Real.volume_real_Ico, ← sub_div, add_sub_cancel_left, max_eq_left (by positivity)]

theorem density_nonneg (D : Set ℤ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    0 ≤ density D n t x y :=
  div_nonneg (prob_nonneg (div_nonneg ht (sq_nonneg _)) D _ _) (by positivity)

theorem tile_integral (D : Set ℤ) {n : ℕ} (hn : 0 < n) (t y : ℝ) (j : ℤ) :
    (∫ x in tile n j, density D n t x y) =
      prob D (t/(1/(n:ℝ))^2) (cell n y) j := by
  have h : Set.EqOn (fun x => density D n t x y)
      (fun _ => kernel D (1/n) t (cell n y) j) (tile n j) := by
    intro x hx
    simp only [density, (tile_iff hn _ _).mp hx]
  rw [setIntegral_congr_fun (show MeasurableSet (tile n j) from measurableSet_Ico) h, setIntegral_const,
    tile_length hn, smul_eq_mul, kernel, mul_div_cancel₀ _ (by positivity : (1:ℝ)/n ≠ 0)]

theorem density_integrable (D : Set ℤ) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) (y : ℝ) : Integrable (fun x => density D n t x y) := by
  rw [← integrableOn_univ, ← tile_cover hn]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro j
    have hi : IntegrableOn (fun _ : ℝ => kernel D (1/n) t (cell n y) j) (tile n j) :=
      integrableOn_const (by simp [tile])
    refine hi.congr_fun ?_ measurableSet_Ico
    intro x hx
    simp only [density, (tile_iff hn _ _).mp hx]
  · simp_rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg D n ht _ y), tile_integral D hn t y]
    exact (prob_mass (div_nonneg ht (sq_nonneg _)) D _).summable

theorem density_mass (D : Set ℤ) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) (y : ℝ) :
    (∫ x, density D n t x y) = ∑' j, prob D (t/(1/(n:ℝ))^2) (cell n y) j := by
  have h := integral_iUnion (s := tile n) (fun _ => measurableSet_Ico) (tile_disjoint hn)
    (density_integrable D hn ht y).integrableOn
  simpa only [tile_cover hn, setIntegral_univ, tile_integral D hn t y] using h

theorem density_mass_le (D : Set ℤ) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) (y : ℝ) : (∫ x, density D n t x y) ≤ 1 := by
  rw [density_mass D hn ht y]
  exact mass_le_one (div_nonneg ht (sq_nonneg _)) _ _

theorem free_density_mass {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) (y : ℝ) : (∫ x, density Set.univ n t x y) = 1 := by
  rw [density_mass Set.univ hn ht y]
  exact (free_mass (div_nonneg ht (sq_nonneg _)) _).tsum_eq

theorem heat_integrable {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => heatKernel t (x-y)) := by
  simpa only [show ∀ x : ℝ, heatKernel t (y-x) = heatKernel t (x-y) by
    intro x; rw [← neg_sub x y, heatKernel_neg]] using integrable_heatKernel_sub ht y

theorem heat_mass {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ x, heatKernel t (x-y)) = 1 := by
  simpa only [show ∀ x : ℝ, heatKernel t (y-x) = heatKernel t (x-y) by
    intro x; rw [← neg_sub x y, heatKernel_neg]] using integral_heatKernel_sub ht y

theorem dominated_min_L1 {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (f : ι → ℝ → ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ)
    (hf : ∀ᶠ n in L, Integrable (f n)) (hnn : ∀ᶠ n in L, ∀ x, 0 ≤ f n x)
    (htotal : ∀ᶠ n in L, (∫ x, f n x) ≤ 1)
    (hp : ∀ x, Tendsto (fun n => f n x) L (𝓝 (heatKernel t (x-y)))) :
    Tendsto (fun n => ∫ x, |f n x - heatKernel t (x-y)|) L (𝓝 0) := by
  let g := fun x => heatKernel t (x-y)
  have hg : Integrable g := heat_integrable ht y
  have hm : Tendsto (fun n => ∫ x, min (f n x) (g x)) L (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
    · filter_upwards [hf] with n hn
      exact (hn.inf hg).aestronglyMeasurable
    · filter_upwards [hnn] with n hpos
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min
          (hpos x) (heatKernel_nonneg _ _))]
        exact min_le_right _ _
    · exact ae_of_all _ fun x => by simpa [g] using (hp x).min (tendsto_const_nhds
        (x := heatKernel t (x-y)))
  have hmass : (∫ x, g x) = 1 := heat_mass ht y
  rw [hmass] at hm
  have hu : Tendsto (fun n => 2 - 2 * ∫ x, min (f n x) (g x)) L (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (hm.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hf, htotal] with n hn h
  change (∫ x, |f n x - g x|) ≤ _
  have he (x : ℝ) : |f n x - g x| = f n x + g x - 2 * min (f n x) (g x) := by
    rcases le_total (f n x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [he]
  have hadd : Integrable (fun x => f n x + g x) := hn.add hg
  have hmin : Integrable (fun x => min (f n x) (g x)) := hn.inf hg
  rw [integral_sub hadd (hmin.const_mul 2),
    integral_add hn hg, integral_const_mul, hmass]
  linarith

theorem spatial_L1 (D : ℕ → Set ℤ) {t : ℝ} (ht : 0 < t) (y : ℝ)
    (hp : ∀ x, Tendsto (fun n => density (D n) n t x y) atTop (𝓝 (heatKernel t (x-y)))) :
    Tendsto (fun n => ∫ x, |density (D n) n t x y - heatKernel t (x-y)|) atTop (𝓝 0) := by
  exact dominated_min_L1 (fun n x => density (D n) n t x y) ht y
    ((eventually_gt_atTop 0).mono fun n hn => density_integrable _ hn ht.le y)
    (Eventually.of_forall fun n x => density_nonneg _ _ ht.le x y)
    ((eventually_gt_atTop 0).mono fun n hn => density_mass_le _ hn ht.le y) hp

theorem free_L1 {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun n => ∫ x, |density Set.univ n t x y - heatKernel t (x-y)|) atTop (𝓝 0) :=
  spatial_L1 (fun _ => Set.univ) ht y fun x => by
    simpa only [heatKernel, ite_eq_left ht] using free_pointwise ht x y

theorem killed_L1 {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun n => ∫ x, |density (box n) n t x y - heatKernel t (x-y)|) atTop (𝓝 0) :=
  spatial_L1 box ht y fun x => by
    simpa only [heatKernel, ite_eq_left ht] using killed_pointwise ht x y

end Unified.Theory12
