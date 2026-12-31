import Unified.Theory12.SpaceTime

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

theorem density_joint {α : Type*} [MeasurableSpace α] (n : ℕ)
    {t x y : α → ℝ} (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => density (box n) n (t a) (x a) (y a)) := by
  have hc : Measurable (cell n) := by unfold cell; apply Measurable.floor; fun_prop
  let F (k : ℕ) (a : α) :=
    clock (t a / (1/(n:ℝ))^2) k * walk (box n) k (cell n (y a)) (cell n (x a))
  have hf (k : ℕ) : Measurable (F k) := by
    have hb : Measurable (fun a => clock (t a/(1/(n:ℝ))^2) k) := by
      unfold clock
      fun_prop
    exact hb.mul ((measurable_of_countable (fun z : ℤ × ℤ => walk (box n) k z.1 z.2)).comp
      ((hc.comp hy).prodMk (hc.comp hx)))
  exact (Measurable.tsum hf).div_const (1/(n:ℝ))

theorem heat_joint {α : Type*} [MeasurableSpace α]
    {t x y : α → ℝ} (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => heatKernel (t a) (x a - y a)) := by
  unfold heatKernel
  refine Measurable.ite (measurableSet_lt measurable_const ht) ?_ measurable_const
  fun_prop

def slab (T : ℝ) := Set.Ioo (0:ℝ) T ×ˢ (Set.univ : Set ℝ)

theorem slab_measurable (T : ℝ) : MeasurableSet (slab T) :=
  measurableSet_Ioo.prod MeasurableSet.univ

def impulse (n : ℕ) (T s y : ℝ) (p : ℝ × ℝ) :=
  (slab T).indicator (err n y) (p + (-s,0))

theorem impulse_joint {α : Type*} [MeasurableSpace α] (n : ℕ) (T : ℝ)
    {s y : α → ℝ} {p : α → ℝ × ℝ} (hs : Measurable s) (hy : Measurable y)
    (hp : Measurable p) : Measurable (fun a => impulse n T (s a) (y a) (p a)) := by
  have hq : Measurable (fun a => p a + (-s a, (0:ℝ))) := hp.add (hs.neg.prodMk measurable_const)
  unfold impulse Set.indicator
  exact Measurable.ite (hq (slab_measurable T))
    ((density_joint n hq.fst hq.snd hy).sub (heat_joint hq.fst hq.snd hy)) measurable_const

theorem impulse_sq (n : ℕ) (T s y : ℝ) :
    (fun p => impulse n T s y p ^ 2) =
      fun p => (slab T).indicator (squareErr n y) (p + (-s,0)) := by
  ext p
  unfold impulse Set.indicator squareErr
  split <;> simp

theorem impulse_integrable {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (s y : ℝ) :
    Integrable (fun p => impulse n T s y p ^ 2) := by
  have hi := square_product hT hn y
  rw [Measure.restrict_prod_eq_prod_univ] at hi
  have h : Integrable ((slab T).indicator (squareErr n y)) :=
    (integrable_indicator_iff (slab_measurable T)).mpr hi
  rw [impulse_sq]
  exact (measurePreserving_add_right volume (-s,0)).integrable_comp_of_integrable h

theorem impulse_integral (n : ℕ) (T s y : ℝ) :
    (∫ p, impulse n T s y p ^ 2) =
      ∫ p, squareErr n y p ∂(volume.restrict (Set.Ioo 0 T)).prod volume := by
  rw [impulse_sq, integral_add_right_eq_self, integral_indicator (slab_measurable T),
    Measure.restrict_prod_eq_prod_univ]
  rfl

def budget (T : ℝ) := ∫ t in Set.Ioo 0 T, 2 * cap t

theorem impulse_bound {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (s y : ℝ) :
    (∫ p, impulse n T s y p ^ 2) ≤ budget T := by
  rw [impulse_integral, integral_prod _ (square_product hT hn y)]
  apply integral_mono_ae (square_product hT hn y).integral_prod_left
    ((cap_integrable hT).const_mul 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (le_abs_self _).trans (square_dom hn ht.1 y)

end Unified.Theory12
