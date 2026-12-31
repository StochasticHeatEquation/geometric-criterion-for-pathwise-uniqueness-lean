import Unified.Theory01.ZoomRatio
import Unified.Local16.ZoomTail
import Unified.Local17.JointScale
import Unified.Local17.PhysicalMoment
import Mathlib.Topology.Algebra.ConstMulAction

open MeasureTheory Set SheTheorem Unified.Gaussian
open Unified.Local17 Unified.Local17.Physical Unified.Local16.Control
open scoped ENNReal ContDiff

noncomputable section
namespace Unified.Theory01

namespace FocusTests

variable {b L : ℝ} {m : ℕ}

theorem inverse_target (hb : 0 < b) (k : ℝ) (π : State) :
    let μ := focus b⁻¹ k 0 π.val
    μ ≠ 0 ∧ focus b k 0 μ = π.val := by
  have e : focus b k 0 (focus b⁻¹ k 0 π.val) = π.val := by
    rw [focus_mul hb (inv_pos.mpr hb), inv_mul_cancel₀ hb.ne', focus_one]
  refine ⟨fun h => π.property ?_, e⟩
  exact e.symm.trans ((congrArg (focus b k 0) h).trans (focus_zero b k 0))

/-- Index zero is reserved for the Gaussian read, also when m = 0. -/
def tests (b k : ℝ) (g : Fin m → ℝ → ℝ) : Fin (m+1) → ℝ → ℝ :=
  Fin.cons (fun x => b ^ (-k) * heatKernel (128*b) x)
    (fun i x => b ^ (-k-1/2) * g i (x / Real.sqrt b))

theorem physical (hb : 0 < b) (k : ℝ) (g : Fin m → ℝ → ℝ) (hg : ∀ i, IsTest (g i)) :
    ∀ j, ZoomPhysical b (tests b k g j) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact Or.inr ⟨b ^ (-k),by simp [tests]⟩
  · simp only [tests, Fin.cons_succ]
    left
    refine ⟨contDiff_const.mul ((hg i).1.comp
      (show ContDiff ℝ ∞ (fun x : ℝ => x / Real.sqrt b) by fun_prop)),?_⟩
    have hs : HasCompactSupport (fun x : ℝ => g i (x / Real.sqrt b)) := by
      simpa only [smul_eq_mul,div_eq_inv_mul] using
        (hg i).2.comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hb).ne')
    exact hs.mul_left (f := fun _ => b ^ (-k-1/2))

theorem read_heat (hb : 0 < b) (k : ℝ) (g : Fin m → ℝ → ℝ) (ν : FM) :
    pair ν (tests b k g 0) = moment (focus b k 0 ν) 128 := by
  rw [focus_moment hb, mul_comm b 128]
  simp only [pair,tests,Fin.cons_zero,moment,integral_const_mul]

theorem read_test (hb : 0 < b) (k : ℝ) (g : Fin m → ℝ → ℝ) (i : Fin m)
    (hg : IsTest (g i)) (ν : FM) :
    pair ν (tests b k g i.succ) = pair (focus b k 0 ν) (g i) := by
  simp only [pair,tests,Fin.cons_succ]
  change _ = ∫ x, g i x ∂(ENNReal.ofReal (b ^ (-k-1/2)) •
    (ν : Measure ℝ).map (fun z => (z-0)/Real.sqrt b))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) (hg.1.continuous.aestronglyMeasurable), integral_const_mul]
  simp only [sub_zero]

theorem box_iff (L : ℝ) (ξ : State) : ξ ∈ box Y Z L ↔ ξ.val ∈ zoomBox L := by
  change moment ξ.val 128 ≤ L ∧ L⁻¹ ≤ moment ξ.val 1 ↔
    1/L ≤ moment ξ.val 1 ∧ moment ξ.val 128 ≤ L
  rw [one_div,and_comm]

/-- Only the starting box excludes zero. The kernel endpoint can be zero. -/
theorem image_box (hl : 0 < L) :
    (fun ξ : State => ξ.val) '' box Y Z L = zoomBox L := by
  ext ν
  constructor
  · rintro ⟨ξ,hξ,rfl⟩
    exact (box_iff L ξ).mp hξ
  intro h
  have hn : ν ≠ 0 := by
    intro e
    have z := h.1
    rw [e] at z
    have pos : 0 < 1 / L := by positivity
    exact pos.not_ge (by simpa [pair] using z)
  exact ⟨⟨ν,hn⟩,(box_iff L ⟨ν,hn⟩).mpr h,rfl⟩

end FocusTests

open FocusTests

/-- The physical family reads every endpoint, without removing a possible
extinction atom. The equality holds for any radius, in particular for δ > 0. -/
theorem zoom_focus_test_preimage {b : ℝ} (hb : 0 < b) (k : ℝ)
    (π : State) {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, IsTest (g i)) (δ : ℝ) :
    let μ := focus b⁻¹ k 0 π.val
    let f := tests b k g
    μ ≠ 0 ∧ focus b k 0 μ = π.val ∧ (∀ j, ZoomPhysical b (f j)) ∧
    (∀ ν : FM, pair ν (f 0) = moment (focus b k 0 ν) 128 ∧
      ∀ i : Fin m, pair ν (f i.succ) = pair (focus b k 0 ν) (g i)) ∧
    focus b k 0 ⁻¹' neighborhood g π δ =
      {ν : FM | ∀ j, |pair ν (f j) - pair μ (f j)| < δ} := by
  obtain ⟨hn,he⟩ := inverse_target hb k π
  refine ⟨hn,he,physical hb k g hg,fun ν =>
    ⟨read_heat hb k g ν,fun i => read_test hb k g i (hg i) ν⟩,?_⟩
  ext ν
  change (|moment (focus b k 0 ν) 128 - moment π.val 128| < δ ∧
    ∀ i, |pair (focus b k 0 ν) (g i) - pair π.val (g i)| < δ) ↔
    ∀ j, |pair ν (tests b k g j) - pair (focus b⁻¹ k 0 π.val) (tests b k g j)| < δ
  rw [Fin.forall_fin_succ,read_heat hb,read_heat hb,he]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [read_test hb k g i (hg i),read_test hb k g i (hg i),he]

/-- Only the unscaled hitting estimate is an input. The same real lower
bound is passed to the focused kernel as an ENNReal without changing time. -/
theorem zoom_access_of_physical (K : Law) (k : ℝ) {b : ℝ} (hb : 0 < b)
    (lower : ∀ L : ℝ, 0 < L → (zoomBox L).Nonempty →
      ∀ μ : FM, μ ≠ 0 → ∀ (n : ℕ) (f : Fin n → ℝ → ℝ), (∀ j, ZoomPhysical b (f j)) →
      ∀ δ : ℝ, 0 < δ → ∃ p : ℝ, 0 < p ∧ ∀ ξ ∈ zoomBox L, ENNReal.ofReal p ≤
        K (1-b).toNNReal ξ {ν | ∀ j, |pair ν (f j) - pair μ (f j)| < δ}) :
    zoomAccess K k b := by
  intro L hl ne π m g hc hs δ hd
  have nb : (zoomBox L).Nonempty := by rw [← image_box hl]; exact ne.image _
  obtain ⟨hn,_,hf,_,eq⟩ := zoom_focus_test_preimage hb k π g (fun i => ⟨hc i,hs i⟩) δ
  obtain ⟨p,hp,H⟩ := lower L hl nb _ hn (m+1) (tests b k g) hf δ hd
  refine ⟨p,hp,fun ξ hξ => ?_⟩
  rw [eq]
  exact H ξ.val ((box_iff L ξ).mp hξ)

end Unified.Theory01
