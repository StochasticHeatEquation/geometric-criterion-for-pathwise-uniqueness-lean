import Unified.Theory12.SpaceTime

/-! Interfaces for the killed-cell heat limit and the deterministic
cell-mass factor in the correlation inequality. -/
noncomputable section
open MeasureTheory Filter Real Topology SheTheorem
open scoped Matrix BoundedContinuousFunction
namespace Unified.Theory12

def sites (n : ℕ) := Finset.Ico (-((n:ℤ)^2)) ((n:ℤ)^2)

theorem sites_box (n : ℕ) : (sites n : Set ℤ) = box n := by
  ext; simp [sites, box]

def semigroup (n : ℕ) (t : ℝ) :=
  NormedSpace.exp (t • gen (sites n) (1/(n:ℝ)))

theorem density_entry (n : ℕ) (t x y : ℝ) (i j : sites n)
    (hi : cell n y = i.val) (hj : cell n x = j.val) :
    density (box n) n t x y = semigroup n t i j / (1/(n:ℝ)) := by
  rw [density, kernel, hi, hj, semigroup, transition, sites_box]

def factor (n : ℕ) (t : ℝ) (ν : Measure ℝ) (g : ℝ →ᵇ ℝ) :=
  ∑ i : sites n, ν.real (tile n i.val) *
    (semigroup n t *ᵥ (fun j => avg n g j.val)) i

theorem factor_eq (n : ℕ) (t : ℝ) (ν : Measure ℝ) (g : ℝ →ᵇ ℝ) :
    factor n t ν g =
      ∑' i, ν.real (tile n i) * ∑' j, prob (box n) (t/(1/(n:ℝ))^2) i j * avg n g j := by
  have hz (i j : ℤ) (h : i ∉ sites n ∨ j ∉ sites n) :
      prob (box n) (t/(1/(n:ℝ))^2) i j = 0 := by
    have h' : i ∉ box n ∨ j ∉ box n := by rw [← sites_box]; exact h
    simp [prob, walk_exterior (box n) _ i j h']
  have eq (i : sites n) : (semigroup n t *ᵥ (fun j => avg n g j.val)) i =
      ∑' j, prob (box n) (t/(1/(n:ℝ))^2) i.val j * avg n g j := by
    rw [tsum_eq_sum (s := sites n) (fun j hj => by rw [hz _ _ (.inr hj), zero_mul])]
    simp only [Matrix.mulVec, dotProduct, semigroup, transition, sites_box]
    exact (sites n).sum_attach (fun j => prob (box n) (t/(1/(n:ℝ))^2) i.val j * avg n g j)
  unfold factor
  simp_rw [eq]
  rw [tsum_eq_sum (s := sites n) (fun i hi => by simp only [hz i _ (.inl hi), zero_mul, tsum_zero, mul_zero])]
  exact (sites n).sum_attach (fun i => ν.real (tile n i) *
    ∑' j, prob (box n) (t/(1/(n:ℝ))^2) i j * avg n g j)

theorem factor_integral (ν : Measure ℝ) [IsFiniteMeasure ν] {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (g : ℝ →ᵇ ℝ) :
    factor n t ν g = ∫ y, ∫ x, density (box n) n t x y * g x ∂volume ∂ν := by
  rw [factor_eq]
  exact (initial_sum ν hn ht g).symm

theorem factor_limit (ν : Measure ℝ) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t)
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => factor n t ν g) atTop
      (𝓝 (∫ y, ∫ x, heatKernel t (x-y)*g x ∂volume ∂ν)) := by
  simp_rw [factor_eq]
  exact finite_measure_limit ν ht g

def oriented (rev : Bool) (n : ℕ) (t x y : ℝ) :=
  if rev then density (box n) n t y x else density (box n) n t x y

theorem oriented_eq (rev : Bool) (n : ℕ) (t x y : ℝ) :
    oriented rev n t x y = density (box n) n t x y := by
  cases rev
  · rfl
  · exact backward n t y x

theorem cap_scale {t : ℝ} (ht : 0 < t) : cap t = cap 1 / √t := by
  unfold cap
  rw [show π/(2*t/π^2) = π/(2*1/π^2)/t by field_simp, Real.sqrt_div (x := π/(2*1/π^2)) (by positivity)]
  ring

theorem killed_cell_heat_convergence (rev : Bool) (y : ℝ) {t T : ℝ}
    (ht : 0 < t) :
    (∀ n : ℕ, 2 ≤ n →
      (∀ x, 0 ≤ oriented rev n t x y ∧ oriented rev n t x y ≤ cap 1 / √t) ∧
      Integrable (fun x => oriented rev n t x y) ∧
      (∫ x, oriented rev n t x y) ≤ 1) ∧
    (∀ x, Tendsto (fun n => oriented rev n t x y) atTop (𝓝 (heatKernel t (x-y)))) ∧
    Tendsto (fun n => ∫ x, |oriented rev n t x y - heatKernel t (x-y)|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : ℝ × ℝ, (oriented rev n p.1 p.2 y - heatKernel p.1 (p.2-y))^2
      ∂(volume.restrict (Set.Ioo 0 T)).prod volume) atTop (𝓝 0) := by
  simp_rw [oriented_eq]
  refine ⟨?_, ?_, killed_L1 ht y, space_time_any T y⟩
  · intro n hn
    have hp : 0 < n := by omega
    exact ⟨fun x => ⟨density_nonneg _ _ ht.le _ _,
      (density_cap _ hp ht x y).trans_eq (cap_scale ht)⟩,
      density_integrable _ hp ht.le y, density_mass_le _ hp ht.le y⟩
  · intro x
    simpa only [heatKernel, ite_eq_left ht] using killed_pointwise ht x y

end Unified.Theory12
