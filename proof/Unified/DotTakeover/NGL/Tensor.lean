import Unified.DotTakeover.NGL.Slot
import Unified.DotTakeover.NTA.Slots
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {n : ℕ} {T t : ℝ≥0} [F.IsRightContinuous] [F.IsComplete P]

theorem normalized_result (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4)
    {G : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ G) (hu : ∀ p, |G p| ≤ 1)
    (hb : NTA.BoundedDerivatives G) :
    let σ := shapeStop X u a (2*γ) n T t
    let B := Bsharp x₀ β p
    let K := fun y z => G (y,z)
    Result P μ X u γ σ t B i c h k x K (∫ v, slotTerm X u B h k x K v ∂stopped P σ) := by
  intro σ B K
  obtain ⟨R,hr⟩ := NTA.normalized_tensor_approximation (ha.trans_le hh) x hf hu hb
  obtain ⟨h₁,h₂⟩ := hr.heat_slots hf k
  have ht : Approx R K := ⟨fun j => ⟨(hr.sums j).cont.measurable,hr.unit j⟩,
    ⟨hf.continuous.measurable,fun y z => hu (y,z)⟩,hr.pointwise⟩
  exact fixed_smoothing S ha hn T t hh hc k x hx hβ p i ht hr.sums h₁ h₂

theorem smooth_integral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun r => ∫ y in (0:ℝ)..r, f y) := by
  have h := hf.continuous
  have hd (x : ℝ) : HasDerivAt (fun r => ∫ y in (0:ℝ)..r, f y) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,?_⟩
  rwa [funext fun r => (hd r).deriv]

theorem smooth_cusp (l : ℝ) {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : ContDiff ℝ ∞ (smoothCusp l φ) := by
  rw [funext (split_cusp l hf.continuous hk)]
  apply ContDiff.add
  · let f := fun y => Real.exp (l*y) * φ y
    have h : ContDiff ℝ ∞ f := by unfold f; fun_prop
    have hi : Integrable f volume := h.continuous.integrable_of_hasCompactSupport
      (hk.mul_left (f := fun y => Real.exp (l*y)))
    have he : (fun r => ∫ y in Iio r, f y) =
        fun r => (∫ y in (0:ℝ)..r, f y) + ∫ y in Iio 0, f y := by
      funext r
      rw [← intervalIntegral.integral_Iio_sub_Iio' hi.integrableOn hi.integrableOn,sub_add_cancel]
    have hh : ContDiff ℝ ∞ (fun r => ∫ y in Iio r, f y) := by
      rw [he]; exact (smooth_integral h).add contDiff_const
    exact (show ContDiff ℝ ∞ (fun r : ℝ => Real.exp (-(l*r))) by fun_prop).mul hh
  · let f := fun y => Real.exp (-(l*y)) * φ y
    have h : ContDiff ℝ ∞ f := by unfold f; fun_prop
    have hi : Integrable f volume := h.continuous.integrable_of_hasCompactSupport
      (hk.mul_left (f := fun y => Real.exp (-(l*y))))
    have he : (fun r => ∫ y in Ici r, f y) =
        fun r => (∫ y in Ici 0, f y) - ∫ y in (0:ℝ)..r, f y := by
      funext r
      rw [← intervalIntegral.integral_Ici_sub_Ici' hi.integrableOn hi.integrableOn,sub_sub_cancel]
    have hh : ContDiff ℝ ∞ (fun r => ∫ y in Ici r, f y) := by
      rw [he]; exact contDiff_const.sub (smooth_integral h)
    exact (show ContDiff ℝ ∞ (fun r : ℝ => Real.exp (l*r)) by fun_prop).mul hh

def plane (f : ℝ → ℝ) (d : ℝ) (q : ℝ × ℝ) := f (d*(q.1-q.2))
def factor (d : ℝ) (j : Bool) : ℝ := if j then -d else d

theorem smooth_plane {f : ℝ → ℝ} (d : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (plane f d) := hf.comp (by fun_prop : ContDiff ℝ ∞
      (fun q : ℝ × ℝ => d*(q.1-q.2)))

theorem plane_D {f f' : ℝ → ℝ} (d : ℝ) (j : Bool) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ r, HasDerivAt f (f' r) r) :
    NTA.D j (plane f d) = plane (fun r => f' r * factor d j) d := by
  funext ⟨u,v⟩
  have ht := smooth_plane d hf
  cases j
  · rw [NTA.D_x ht]
    have H : HasDerivAt (fun t => d*(t-v)) d u := by
      simpa using ((hasDerivAt_id' u).sub_const v).const_mul d
    exact ((hd _).comp (h := fun t => d*(t-v)) u H).deriv
  · rw [NTA.D_y ht]
    have H : HasDerivAt (fun t => d*(u-t)) (-d) v := by
      simpa using ((hasDerivAt_id' v).const_sub u).const_mul d
    exact ((hd _).comp (h := fun t => d*(u-t)) v H).deriv

theorem cusp_bounded (d : ℝ) {l : ℝ} (hl : 0 ≤ l) {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1) :
    NTA.BoundedDerivatives (plane (smoothCusp l φ) d) := by
  have h := smooth_cusp l hf hk
  have hd := cusp_deriv l hf.continuous hk
  have hs : ContDiff ℝ ∞ (Theory09.slope l φ) := by
    rw [← funext (fun x => (hd x).deriv)]
    exact (contDiff_infty_iff_deriv.mp h).2
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf.continuous
  have hb (r) : |l^2*smoothCusp l φ r - 2*l*φ r| ≤ l^2 + 2*l*C := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul (2*l),abs_of_nonneg (sq_nonneg l),
      abs_of_nonneg (show 0 ≤ 2*l by positivity)]
    exact add_le_add (mul_le_of_le_one_right (sq_nonneg _)
      (cusp_unit l hf.continuous hk hl hn hi r)) (mul_le_mul_of_nonneg_left (hC r) (by positivity))
  have ha (j) : |factor d j| = |d| := by cases j <;> simp [factor]
  refine ⟨max (l * |d|) ((l^2 + 2*l*C) * |d| * |d|),?_,?_⟩
  · intro j q
    rw [plane_D d j h hd]
    apply le_max_of_le_left
    simp only [plane,abs_mul,ha]
    exact mul_le_mul_of_nonneg_right (slope_bound hf.continuous hk hn hi hl _) (abs_nonneg _)
  · intro i j q
    have hh : ContDiff ℝ ∞ (fun r => Theory09.slope l φ r * factor d j) :=
      hs.mul contDiff_const
    rw [plane_D d j h hd,plane_D d i hh
      (fun r => (cusp_second l hf.continuous hk r).mul_const (factor d j))]
    apply le_max_of_le_right
    unfold plane
    rw [abs_mul,abs_mul _ (factor d j),ha,ha]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)) (abs_nonneg _)

#print axioms normalized_result
#print axioms cusp_bounded
end Unified.NGL
