import Unified.Theory08.State
import Unified.Theory08.Tests
import Unified.Theory08.Convergence

open MeasureTheory Set
noncomputable section
namespace Unified.Theory08

def inserted (F : Test) (a T : ℝ → ℝ) (m : Measure ℝ) (y w : ℝ) :=
  let m' := m + ENNReal.ofReal w • Measure.dirac y
  F (∫ r, a r ∂m') (normalized a T m')

variable {a T : ℝ → ℝ} {m : Measure ℝ} {y : ℝ}

theorem inserted_eq (F : Test) (ha : ∀ r, 0 ≤ a r) (ht : Measurable T)
    (hz : 0 < ∫ r, a r ∂m) (y : ℝ) :
    EqOn (inserted F a T m y)
      (physical (∫ r, a r ∂m) (a y / (∫ r, a r ∂m))
        (relative F (∫ r, a r ∂m) (normalized a T m) (T y))) (Ici 0) := by
  intro w hw
  dsimp only [inserted,physical,relative]
  rw [new_mass hz hw y, normalized_insert ha ht hz hw y, mul_div_cancel₀ _ hz.ne']

theorem rightD_congr {u v : ℝ → ℝ} (h : EqOn u v (Ici 0)) :
    EqOn (rightD u) (rightD v) (Ici 0) :=
  fun _ hx => derivWithin_congr h (h hx)

theorem levy_congr (α : Stable.Index) {u v : ℝ → ℝ} (h : EqOn u v (Ici 0)) :
    levy α u = levy α v := by
  unfold levy
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change compError u x * Stable.density α x = compError v x * Stable.density α x
  have hx' : x ∈ Ici (0:ℝ) := Ioi_subset_Ici_self hx
  have h0 : (0:ℝ) ∈ Ici (0:ℝ) := self_mem_Ici
  simp only [compError,h hx',h h0,rightD_congr h h0]

/-- Both physical mark generators for a smooth relative test at the same state. -/
theorem inserted_noise (F : Test) (ha : ∀ r, 0 ≤ a r) (ht : Measurable T)
    (hz : 0 < ∫ r, a r ∂m) (hy : 0 < a y)
    (hd : ContDiffOn ℝ 2 (relative F (∫ r, a r ∂m) (normalized a T m) (T y)) (Ici 0)) :
    let z := ∫ r, a r ∂m
    let u := relative F z (normalized a T m) (T y)
    (∀ α : Stable.Index, levy α (inserted F a T m y) = z * (a y/z)^α.val * levy α u) ∧
    rightD (rightD (inserted F a T m y)) 0 = a y ^ 2 / z * rightD (rightD u) 0 := by
  intro z u
  have he := inserted_eq F ha ht hz y
  have hρ := div_pos hy hz
  have h1 := (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mp hd
  constructor
  · intro α
    rw [levy_congr α he]
    exact levy_physical α z hρ (h1.1 0 self_mem_Ici)
  · rw [rightD_congr (rightD_congr he) self_mem_Ici,
      physical_second z hρ h1.1 (h1.2.2.differentiableOn one_ne_zero 0 self_mem_Ici),
      gaussian_scale hz]

theorem endpoint {α j p β d : ℝ} (hj : j < 3*(α-1)/2)
    (hp : p = α-1) (hβ : β = j-1) (hd : p = d+β) (hα : α = 2) :
    p = 1 ∧ 1-p = 0 ∧ d/(1-β) = 1 ∧ 1-d = j-1 := by
  have h : d = 1-β := by linarith
  have hn : 0 < 1-β := by linarith
  exact ⟨by linarith, by linarith, by rw [h,div_self hn.ne'], by linarith⟩

end Unified.Theory08
