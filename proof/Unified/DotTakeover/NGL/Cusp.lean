import Unified.DotTakeover.NGL.Tensor
open scoped ContDiff
noncomputable section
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

def smooth (c h : ℝ) (φ : ℝ → ℝ) (η y z : ℝ) :=
  plane (smoothCusp (119/100) (dilate φ η)) (Real.sqrt (c/h)) (y,z)

def sharp (c h x y z : ℝ) :=
  originalK (shapeCoordinate c h x y) (shapeCoordinate c h x z)

theorem Good.pull (g : Good K) {e : ℝ → ℝ} (he : Measurable e) :
    Good (fun y z => K (e y) (e z)) := by
  have hd : Measurable (fun p : ℝ × ℝ => (e p.1,e p.2)) :=
    (he.comp measurable_fst).prodMk (he.comp measurable_snd)
  exact ⟨g.1.comp hd,fun y z => g.2 (e y) (e z)⟩

theorem original_good : Good originalK := ⟨originalK_meas,originalK_bound⟩

theorem sharp_good (c h x : ℝ) : Good (sharp c h x) :=
  original_good.pull (coordinate_measurable c h x)

theorem sharp_eq (c h x y z : ℝ) :
    sharp c h x y z = Real.exp (-(119/100:ℝ)*|Real.sqrt (c/h)*(y-z)|) := by
  unfold sharp originalK shapeCoordinate
  rw [show Real.sqrt (c/h)*(y-x) - Real.sqrt (c/h)*(z-x) =
    Real.sqrt (c/h)*(y-z) by ring]

variable {φ : ℝ → ℝ} {η : ℝ}

theorem smooth_good (c h : ℝ) (hf : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1) (hη : 0 < η) : Good (smooth c h φ η) := by
  obtain ⟨ht,_,hb,_⟩ := smooth_bounds (by norm_num : (0:ℝ) ≤ 119/100) hf hk hn hi hη
  exact ⟨ht.measurable.comp (measurable_const.mul (measurable_fst.sub measurable_snd)),
    fun _ _ => hb _⟩

theorem dilated_smooth (hf : ContDiff ℝ ∞ φ) (η : ℝ) : ContDiff ℝ ∞ (dilate φ η) :=
  contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))

theorem plane_unit (d : ℝ) {l : ℝ} (hl : 0 ≤ l) (hf : Continuous φ)
    (hk : HasCompactSupport φ) (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1) (q : ℝ × ℝ) :
    |plane (smoothCusp l φ) d q| ≤ 1 :=
  cusp_unit l hf hk hl hn hi (d*(q.1-q.2))

theorem smooth_result (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4)
    (hf : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hnn : ∀ r, 0 ≤ φ r)
    (hi : (∫ r, φ r) = 1) (hη : 0 < η) :
    let σ := shapeStop X u a (2*γ) n T t
    let B := Bsharp x₀ β p
    let K := smooth c h φ η
    Result P μ X u γ σ t B i c h k x K (∫ v, slotTerm X u B h k x K v ∂stopped P σ) := by
  obtain ⟨_,hd',hp,h₀⟩ := dilate_data hf.continuous hk hnn hi hη
  have hd := dilated_smooth hf η
  have hl : (0:ℝ) ≤ 119/100 := by norm_num
  exact normalized_result S ha hn T t hh hc k x hx hβ p i
    (G := plane (smoothCusp (119/100) (dilate φ η)) (Real.sqrt (c/h)))
    (smooth_plane (Real.sqrt (c/h)) (smooth_cusp (119/100) hd hd'))
    (plane_unit (Real.sqrt (c/h)) hl hd.continuous hd' hp h₀)
    (cusp_bounded (Real.sqrt (c/h)) hl hd hd' hp h₀)

def sharpVariation (X : Paths.Process Ω) (u : Paths.Field Ω) (c h k x : ℝ) (v : Ω × ℝ) :=
  let d := Real.sqrt (c/h)
  let l := (119/100:ℝ)
  regularHeat X h k x d l v + (-2*l*(c/h))*shapeDiagonal u d x (weight h k x) v

def sharpSlot (X : Paths.Process Ω) (u : Paths.Field Ω) (B : ℝ → ℝ)
    (c h k x : ℝ) (v : Ω × ℝ) := coeff u B h k x v * sharpVariation X u c h k x v

theorem sharp_result_of_bump (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4)
    (hf : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hnn : ∀ r, 0 ≤ φ r)
    (hi : (∫ r, φ r) = 1) (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let σ := shapeStop X u a (2*γ) n T t
    let B := Bsharp x₀ β p
    Integrable (sharpSlot X u B c h k x) (stopped P σ) ∧
    Result P μ X u γ σ t B i c h k x (sharp c h x)
      (∫ v, sharpSlot X u B c h k x v ∂stopped P σ) := by
  intro σ B
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he (j) : 0 < ε j := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall he⟩
  have hA : Approx (fun j => smooth c h φ (ε j)) (sharp c h x) := by
    refine ⟨fun j => smooth_good c h hf.continuous hk hnn hi (he j),sharp_good c h x,fun y z => ?_⟩
    rw [sharp_eq]
    exact (smooth_limit hf.continuous hk hnn hi (by norm_num : (0:ℝ) ≤ 119/100)
      (Real.sqrt (c/h)*(y-z))).comp ht
  have hp := original_weighted_heat_pass S.paths ha (2*γ) n hn T t hh k x hc
    hf.continuous hk hnn hi hs hx hβ p
  exact ⟨hp.2.1, result_limit S ha hn T t hh hc k x hx hβ p i hA
    (q := fun j => ∫ v, slotTerm X u B h k x (smooth c h φ (ε j)) v ∂stopped P σ)
    (hp.2.2.comp ht)
    (fun j => smooth_result S ha hn T t hh hc k x hx hβ p i hf hk hnn hi (he j))⟩

theorem sharp_result (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u a (2*γ) n T t
    let B := Bsharp x₀ β p
    Integrable (sharpSlot X u B c h k x) (stopped P σ) ∧
    Result P μ X u γ σ t B i c h k x (sharp c h x)
      (∫ v, sharpSlot X u B c h k x v ∂stopped P σ) := by
  let b : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hs (r : ℝ) (hr : 1 ≤ |r|) : b.normed volume r = 0 := by
    by_contra h
    have he : r ∈ Function.support (b.normed volume) := h
    rw [b.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at he
    exact hr.not_gt he
  exact sharp_result_of_bump S ha hn T t hh hc k x hx hβ p i
    (b.contDiff_normed (n := ⊤)) b.hasCompactSupport_normed b.nonneg_normed b.integral_normed hs

#print axioms sharp_result
end Unified.NGL
