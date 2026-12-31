import Unified.Theory12.Theorems
import Unified.Theory12.Lag

/-! V8 killed-cell-heat-convergence-proof, statement 6e081719ea8ffc4d290665d659d5d2a0d1f00d76ae1f7bd7741016b92a6c529d.
    Both kernels are identified with the finite matrix exponential on the
    half-open box. We include actual square integrability of each density
    and the target as well as convergence of the squared error integral. -/

noncomputable section
open MeasureTheory Filter Real Topology SheTheorem
namespace Unified.Theory12.V8Cell

theorem killed_cell_identification (rev : Bool) {n : ℕ} (hn : 2 ≤ n) (t x y : ℝ) :
    (∀ i j : sites n, y ∈ tile n i.val → x ∈ tile n j.val →
      oriented rev n t x y = semigroup n t i j / (1/(n:ℝ))) ∧
    ((y ∉ Set.Ico (-(n:ℝ)) (n:ℝ) ∨ x ∉ Set.Ico (-(n:ℝ)) (n:ℝ)) →
      oriented rev n t x y = 0) := by
  have hp : 0 < n := by omega
  rw [oriented_eq]
  exact ⟨fun i j hi hj => density_entry n t x y i j
    ((tile_iff hp _ _).mp hi) ((tile_iff hp _ _).mp hj), density_exterior hp t x y⟩

private theorem kernel_mem_two (T : ℝ) (f : ℝ × ℝ → ℝ) (hm : Measurable f)
    (hb : ∀ t : ℝ, 0 < t → (∀ x, 0 ≤ f (t,x) ∧ f (t,x) ≤ cap t) ∧
      Integrable (fun x => f (t,x)) ∧ (∫ x, f (t,x)) ≤ 1) :
    MemLp f 2 ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  rcases lt_or_ge 0 T with hT | hT
  · have hs : Measurable (fun p => f p ^ 2) := hm.pow_const 2
    have hi (t : ℝ) (ht : 0 < t) : Integrable (fun x => f (t,x) ^ 2) := by
      obtain ⟨hf, h, _⟩ := hb t ht
      simp only [sq]
      exact h.mul_bdd h.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hf x).1]
        exact (hf x).2)
    rw [integrable_prod_iff hs.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := T))]
        with t ht
      exact hi t ht.1
    · have he (p : ℝ × ℝ) : ‖f p ^ 2‖ = f p ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [he]
      refine (cap_integrable hT).mono'
        hs.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨hf, h, hmass⟩ := hb t ht.1
      have h0 : 0 ≤ ∫ x, f (t,x)^2 := integral_nonneg fun _ => sq_nonneg _
      rw [Real.norm_of_nonneg h0]
      calc
        (∫ x, f (t,x)^2) ≤ ∫ x, f (t,x) * cap t := by
          apply integral_mono (hi t ht.1) (h.mul_const _)
          intro x
          dsimp only
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hf x).2 (hf x).1
        _ ≤ cap t := by
          rw [integral_mul_const]
          exact mul_le_of_le_one_left (cap_nonneg t) hmass
  · simp [Set.Ioo_eq_empty_of_le hT]

theorem killed_cell_mem_two (rev : Bool) (T y : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    MemLp (fun p : ℝ × ℝ => oriented rev n p.1 p.2 y) 2
        ((volume.restrict (Set.Ioo 0 T)).prod volume) ∧
    MemLp (fun p : ℝ × ℝ => heatKernel p.1 (p.2-y)) 2
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
  have hp : 0 < n := by omega
  simp_rw [oriented_eq]
  constructor
  · refine kernel_mem_two T _ (density_joint n measurable_fst measurable_snd measurable_const) ?_
    exact fun t ht => ⟨fun x => ⟨density_nonneg _ _ ht.le x y, density_cap _ hp ht x y⟩,
      density_integrable _ hp ht.le y, density_mass_le _ hp ht.le y⟩
  · refine kernel_mem_two T _ (heat_joint measurable_fst measurable_snd measurable_const) ?_
    exact fun t ht => ⟨fun x => ⟨heatKernel_nonneg _ _, heat_cap ht x y⟩,
      heat_integrable ht y, (heat_mass ht y).le⟩

theorem killed_cell_heat_full (rev : Bool) (y T : ℝ) {t : ℝ} (ht : 0 < t) :
    (∀ n : ℕ, 2 ≤ n →
      (∀ x, 0 ≤ oriented rev n t x y ∧ oriented rev n t x y ≤ cap 1 / √t) ∧
      Integrable (fun x => oriented rev n t x y) ∧
      (∫ x, oriented rev n t x y) ≤ 1 ∧
      MemLp (fun p : ℝ × ℝ => oriented rev n p.1 p.2 y) 2
        ((volume.restrict (Set.Ioo 0 T)).prod volume)) ∧
    MemLp (fun p : ℝ × ℝ => heatKernel p.1 (p.2-y)) 2
      ((volume.restrict (Set.Ioo 0 T)).prod volume) ∧
    (∀ x, Tendsto (fun n => oriented rev n t x y) atTop (𝓝 (heatKernel t (x-y)))) ∧
    Tendsto (fun n => ∫ x, |oriented rev n t x y - heatKernel t (x-y)|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : ℝ × ℝ, (oriented rev n p.1 p.2 y - heatKernel p.1 (p.2-y))^2
      ∂(volume.restrict (Set.Ioo 0 T)).prod volume) atTop (𝓝 0) := by
  obtain ⟨hb,hpt,h1,h2⟩ := killed_cell_heat_convergence (T := T) rev y ht
  refine ⟨?_, (killed_cell_mem_two rev T y (n := 2) le_rfl).2, hpt, h1, h2⟩
  intro n hn
  obtain ⟨hcap,hi,hm⟩ := hb n hn
  exact ⟨hcap,hi,hm,(killed_cell_mem_two rev T y hn).1⟩

end Unified.Theory12.V8Cell
