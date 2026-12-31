import Group15V2.Free
import Actual.Recipe

open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

set_option maxHeartbeats 400000
attribute [local irreducible] value kernel full
variable {H : Set ℝ} {d : ℝ} (p : Scheme) {β σ : Start}

def solution (H : Set ℝ) (d : ℝ) (p : Scheme) (β : Start) :=
  value (kernel (weight H d p.C)) (start H d p.C β) p.n p.ξ p.γ p.c p.C

theorem measurable_solution (oh : IsOpen H) :
    Measurable (Function.uncurry (solution H d p)) :=
  joint_solution oh.measurableSet d p.n p.ξ p.γ p.c p.C

def freeStart (p : Scheme) (σ : Start) (q : Plane) := Real.exp (-p.C*q.1) * HeatStart.evolve σ q.1 q.2

theorem initial (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (le : β.toMeasure ≤ σ.toMeasure) :
    ∀ q : Plane, start H d p.C β q ∈ Icc 0 (freeStart p σ q) := by
  intro q
  rcases q with ⟨t,x⟩
  by_cases ht : 0 < t
  · have h := initialOrder side ht le x
    by_cases hx : x ∈ H
    · have he : (∫ y, killed H d t x y ∂β.toMeasure) =
          HeatStart.evolve β t x - HeatStart.evolve β t (2*d-x) := by
        rw [HeatStart.evolve,HeatStart.evolve,← integral_sub (HeatStart.slice_integrable β ht x)
          (HeatStart.slice_integrable β ht (2*d-x))]
        apply integral_congr_ae
        filter_upwards [hb] with y hy
        simp [killed,hx,hy]
      rw [he] at h
      simp only [start,hx,ite_true]
      exact ⟨mul_nonneg (Real.exp_pos _).le h.1,mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le⟩
    · simp only [start,hx,ite_false]
      exact ⟨le_rfl,mul_nonneg (Real.exp_pos _).le (HeatStart.nonneg _ _ _)⟩
  · simp [start,freeStart,HeatStart.evolve,heatKernel,ht]

theorem supersol (hu : p.A = univ) (σ : Start) (z : Plane) :
    step (kernel (freeWeight p.C) z) univ p.n p.ξ p.γ p.c p.C (freeStart p σ z) (full p σ) ≤ full p σ z := by
  unfold step freeStart
  exact (free p hu σ z).2

theorem iterate_meas (mh : MeasurableSet H) (β : Start) (j : ℕ) :
    Measurable (iter (kernel (weight H d p.C)) (start H d p.C β) p.n p.ξ p.γ p.c p.C j) :=
  (iter_joint (weight_meas mh d p.C) (fun _ _ => ENNReal.ofReal_lt_top)
      (start_meas mh d p.C) p.n p.ξ p.γ p.c p.C j).comp
        (f:=fun q : Plane => (β,q)) (measurable_const.prodMk measurable_id)

theorem solve (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (le : β.toMeasure ≤ σ.toMeasure) :
    let u := solution H d p β
    Measurable u ∧ ∀ z : Plane, u z ∈ Icc 0 (full p σ z) ∧
      Tendsto (fun j => iter (kernel (weight H d p.C)) (start H d p.C β) p.n p.ξ p.γ p.c p.C j z) atTop (𝓝 (u z)) ∧
      u z = step (kernel (weight H d p.C) z) univ p.n p.ξ p.γ p.c p.C (start H d p.C β z) u := by
  unfold solution
  have mh : MeasurableSet H := by
    rcases side with rfl|rfl
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  have ha := initial (β:=β) (σ:=σ) p side hb le
  exact picard (n:=p.n) (ξ:=p.ξ) (γ:=p.γ) (c:=p.c) (C:=p.C) (a:=start H d p.C β) (b:=freeStart p σ) (F:=full p σ) p.radius p.shift p.power p.drift (gain_bound p) (K:=kernel (weight H d p.C)) (L:=kernel (freeWeight p.C)) (kernel_le side p.C)
    ha (full_pos p σ) (supersol p hu σ) (fun q => (free p hu σ q).1)
    (iterate_meas (d:=d) p mh β)

#print axioms solve
#print axioms measurable_solution
end Group15V2.Halfline
