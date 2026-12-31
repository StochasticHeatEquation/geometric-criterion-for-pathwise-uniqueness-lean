import Unified.DotTakeover.RSV.Transfer

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

/-- Both branches act on exactly the same relative mark curve. -/
def A (α : ℝ) (u : ℝ → ℝ) : ℝ :=
  if α = 2 then rightD (rightD u) 0
  else ∫ x in Ioi (0:ℝ), compError u x *
    (α*(α-1)/Real.Gamma (2-α) * x^(-1-α))

def N (α : ℝ) (μ : Measure ℝ) (F : Test) (z : ℝ) (n : Measure ℝ) :=
  ∫ t, A α (relative F z n t) ∂μ

theorem A_stable (α : Stable.Index) (u : ℝ → ℝ) :
    A α.val u = levy α u := by
  rw [A, ite_eq_right α.property.2.ne]
  rfl

theorem A_formula {α : ℝ} (hα : α < 2) (u : ℝ → ℝ) :
    A α u = α*(α-1)/Real.Gamma (1-(α-1)) *
      ∫ x in Ioi (0:ℝ), (u x-u 0-x*rightD u 0) * x^(-1-α) := by
  rw [A, ite_eq_right hα.ne, show 1-(α-1) = 2-α by ring, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only [compError]
  ring

@[simp] theorem A_gaussian (u : ℝ → ℝ) :
    A 2 u = rightD (rightD u) 0 := by simp [A]

/-- Differentiability and absolute convergence are separate from the
operator identities because Bochner integration is total in Lean. -/
def Domain (α : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Ici 0) ∧
    (α < 2 → IntegrableOn (fun x : ℝ => compError u x * x^(-1-α)) (Ioi 0))

variable {α z a b e : ℝ} {u B : ℝ → ℝ}

theorem density_remove (s : Stable.Index) (u : ℝ → ℝ)
    (h : IntegrableOn (fun x => compError u x * Stable.density s x) (Ioi 0)) :
    IntegrableOn (fun x : ℝ => compError u x * x^(-1-s.val)) (Ioi 0) := by
  apply (h.integrable.div_const (Stable.coefficient s)).congr
  filter_upwards with x
  change compError u x * (Stable.coefficient s * x^(-1-s.val)) / Stable.coefficient s = _
  field_simp [(Stable.coefficient_pos s).ne']

theorem domain_profile (hα : 1 < α) (h : Profile u B z a b e)
    (hz : 0 < z) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) :
    Domain α u := by
  refine ⟨h.regular hz hb, fun ht => ?_⟩
  let s : Stable.Index := ⟨α,hα,ht⟩
  exact density_remove s _ (h.ibp s hz hb hl).1

theorem primitive_regular (hz : 0 < z) (hb : ContDiffOn ℝ 2 B (Ioi 0))
    (hl : LogBounds B) (n : Measure ℝ) (t : ℝ) :
    ContDiffOn ℝ 2 (relative (primitive B) z n t) (Ici 0) := by
  have hd (x : ℝ) (hx : 0 ≤ x) :=
    primitive_hasDeriv hz (hl.interval hb.continuousOn) hb.continuousOn n t hx
  apply (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mpr
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hf : ContDiffOn ℝ 1 (fun x : ℝ => z*(1+x)) (Ici 0) := by fun_prop
  have hh := (show ContDiffOn ℝ 1 B (Ioi 0) from hb.of_le (by norm_num)).comp hf (by
    intro x hx
    change 0 ≤ x at hx
    change 0 < z*(1+x)
    positivity)
  exact hh.congr fun x hx => (hd x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem domain_primitive (hα : 1 < α)
    (hz : 0 < z) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B)
    (n : Measure ℝ) (t : ℝ) :
    Domain α (relative (primitive B) z n t) := by
  refine ⟨primitive_regular hz hb hl n t, fun ht => ?_⟩
  let s : Stable.Index := ⟨α,hα,ht⟩
  exact density_remove s _ (primitive_stable s hz hb hl n t).1

theorem A_profile (hα : 1 < α) (h₂ : α ≤ 2) (h : Profile u B z a b e)
    (hz : 0 < z) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) :
    let p := α-1
    let D := T₀ p B
    A α u = a*(delta (delta D) z - p*delta D z) +
      b*α*delta D z + e*α*p*D z := by
  rcases lt_or_eq_of_le h₂ with ht | rfl
  · let s : Stable.Index := ⟨α,hα,ht⟩
    have hp : α-1 < 1 := by linarith
    dsimp only
    rw [T₀, ite_eq_right hp.ne]
    exact (A_stable s u).trans (levy_profile s h hz hb hl).2
  · have hj := log_jets hb hl
    have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ B y := by
      filter_upwards [Ioi_mem_nhds hz] with y hy
      exact hj.1.diff y hy
    have hdd := hj.2.2 z hz
    dsimp only
    rw [A_gaussian, show (2:ℝ)-1=1 by norm_num, T₀_one, delta_twice hdd, h.second hd hdd]
    ring

theorem A_primitive (hα : 1 < α) (h₂ : α ≤ 2)
    (hz : 0 < z) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B)
    (n : Measure ℝ) (t : ℝ) :
    A α (relative (primitive B) z n t) = delta (T₀ (α-1) B) z := by
  rcases lt_or_eq_of_le h₂ with ht | rfl
  · let s : Stable.Index := ⟨α,hα,ht⟩
    have hp : α-1 < 1 := by linarith
    rw [T₀, ite_eq_right hp.ne]
    exact (A_stable s _).trans (levy_primitive s hz hb hl n t).2
  · have he := primitive_gaussian (n := n) (Measure.dirac t) hz
      (hl.interval hb.continuousOn) hb.continuousOn ((log_jets hb hl).1.diff z hz)
    rw [A_gaussian, show (2:ℝ)-1=1 by norm_num, T₀_one]
    simpa [gaussian] using he

end Unified.DotTakeover.RSV
