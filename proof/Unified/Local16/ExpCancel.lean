import Unified.Local16.ExpSmooth

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

def missed (c : Control a) (u : Paths.Field Ω) (g : ℝ → ℝ) (ω : Ω) (s x : ℝ) :=
  if c.N < (u s.toNNReal ω x : ℝ) then c.expDt g s x else 0

def errorRate (c : Control a) (X : Paths.Process Ω) (u : Paths.Field Ω) (g : ℝ → ℝ)
    (ω : Ω) (s : ℝ) :=
  1/2 * pair (X s.toNNReal ω) (Mild.spaceDeriv (c.expTest g) s) +
    ∫ y, c.missed u g ω s y * (u s.toNNReal ω y : ℝ)

omit m in
theorem cancel_height (c : Control a) (u : Paths.Field Ω) (g : ℝ → ℝ) (ω : Ω) (s x : ℝ) :
    c.spatial u (c.expTest g s) ω s.toNNReal x =
      (c.missed u g ω s x - c.expDt g s x) * (u s.toNNReal ω x : ℝ) := by
  by_cases hx : (u s.toNNReal ω x : ℝ) ≤ c.N
  · rw [spatial,ite_eq_left hx,missed,ite_eq_right hx.not_gt,expDt]
    ring
  · rw [spatial,ite_eq_right hx,missed,ite_eq_left (not_le.mp hx)]
    ring

private theorem mask_integral {ν : Measure ℝ} [IsFiniteMeasure ν]
    {v : ℝ → ℝ≥0} (hm : Measurable v) {k : ℝ → ℝ} (hd : Measurable k)
    {C : ℝ} (hb : ∀ x, |k x| ≤ C) (n : ℝ) :
    Integrable k ν ∧ Integrable (fun x => if n < (v x : ℝ) then k x else 0) ν := by
  have hi : Integrable k ν := (integrable_const C).mono' hd.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)
  exact ⟨hi,hi.indicator (measurableSet_lt (measurable_const (a := n))
    (measurable_coe_nnreal_real.comp hm))⟩

private theorem pair_cancel (ν : FiniteMeasure ℝ) (k v : ℝ → ℝ)
    (hi : Integrable k (ν : Measure ℝ)) (hj : Integrable v (ν : Measure ℝ)) :
    pair ν (v-k) = pair ν v - pair ν k := integral_sub hj hi

private theorem cancel_pair {ν : FiniteMeasure ℝ} {v : ℝ → ℝ≥0} (hm : Measurable v)
    {k : ℝ → ℝ} (hd : Measurable k) {C : ℝ} (hb : ∀ x, |k x| ≤ C)
    (n : ℝ) (r : ℝ) (f : ℝ → ℝ)
    (he : ∀ x, f x = ((if n < (v x : ℝ) then k x else 0) - k x) * (v x : ℝ))
    (hp : ∀ h : ℝ → ℝ, pair ν h = ∫ x, h x * (v x : ℝ)) :
    r + pair ν k + (∫ x, f x) = r + ∫ x, (if n < (v x : ℝ) then k x else 0) * (v x : ℝ) := by
  let w := fun x => if n < (v x : ℝ) then k x else 0
  obtain ⟨hi,hj⟩ := mask_integral (ν := (ν : Measure ℝ)) hm hd hb n
  have hf : (∫ x, f x) = pair ν (w-k) := by
    rw [hp]
    exact integral_congr_ae (ae_of_all _ he)
  rw [hf,pair_cancel ν k w hi hj,hp w]
  ring

private theorem measurable_dt {φ ψ : Mild.Family} (h : Smooth T φ ψ B) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) (T:ℝ)) : Measurable (ψ s) := (Mild.section_cont h.dt hs).measurable

theorem Profile.cancel (h : Profile c d b L g) (hd : 0 < d) (hT : (T:ℝ) ≤ c.δ)
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T)
    (hp : ∀ k : ℝ → ℝ, pair (X s.toNNReal ω) k = ∫ x, k x * (u s.toNNReal ω x : ℝ)) :
    c.testedRate X u (c.expTest g) (c.expDt g) ω s = c.errorRate X u g ω s := by
  obtain ⟨C,hC⟩ := h.regular hd hT
  have hm : Measurable (u s.toNNReal ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
    exact hu'.comp (measurable_prodMk_left (x := (s.toNNReal,ω)))
  exact cancel_pair hm (measurable_dt hC (Ioc_subset_Icc_self hs)) (C := C)
    (fun x => (hC.bound s (Ioc_subset_Icc_self hs) x).2.2.2) c.N
    (1/2 * pair (X s.toNNReal ω) (Mild.spaceDeriv (c.expTest g) s))
    (c.spatial u (c.expTest g s) ω s.toNNReal) (c.cancel_height u g ω s) hp

theorem JumpTilt.exp_weak [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 0 < d) (hT : (T:ℝ) = c.δ) :
    let H := testInput c.γ u (Mild.onTime T (c.expTest g))
    let k := 15 * max 1 (C a)
    ∃ W : ℝ≥0 → Ω → ℝ, Adapted F W ∧ (∀ ω, IsCadlag (fun t => W t ω)) ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked H)) W ∧
      (∀ᵐ ω ∂Q T, IntegrableOn (c.errorRate X u g ω) (Ioc (0:ℝ) T) volume ∧
        pair (X T ω) g - pair μ (fun x => Real.exp (c.A x) * g x) =
          (∫ s in Ioc (0:ℝ) T, c.errorRate X u g ω s) + W T ω) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size W) T ω)^q ∂Q T) ≤
          ENNReal.ofReal (stableConst k.toReal a.val q) *
            ∫⁻ ω, (noiseClock a H T ω)^(q/a.val) ∂Q T := by
  intro H k
  obtain ⟨B,hB⟩ := h.regular hd hT.le
  obtain ⟨W,ha,hc,hW,he,hq⟩ := j.time_weak hs hB
  refine ⟨W,ha,hc,hW,?_,hq⟩
  filter_upwards [he,(j.equivalent T _).mpr (Mild.current_pair hs.paths T)] with ω hw hp
  have hr : c.testedRate X u (c.expTest g) (c.expDt g) ω =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      c.errorRate X u g ω := by
    filter_upwards [hp,ae_restrict_mem measurableSet_Ioc] with s hsp hst
    exact h.cancel hd hT.le hs.paths.predictable ω hst hsp
  have ht : c.expTest g T = g := by
    funext x
    simp [expTest,multiplier,phase,hT,c.duration.ne']
  have h₀ : c.expTest g 0 = fun x => Real.exp (c.A x) * g x := by
    funext x
    simp [expTest,multiplier,phase]
  have hh := hw.2
  rw [ht,h₀,integral_congr_ae hr] at hh
  exact ⟨hw.1.congr hr,by rw [hh]; ring⟩

end Unified.Local16.Control
