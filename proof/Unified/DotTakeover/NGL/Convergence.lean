import Unified.DotTakeover.NGL.Atom
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}

theorem strong_dct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {V D : Ω → ℝ} (hi : ∀ k, Integrable (U k) P)
    (hd : Integrable D P) (hb : ∀ᵐ p ∂P, ∀ k, ‖U k p‖ ≤ D p)
    (hl : ∀ᵐ p ∂P, Tendsto (fun k => U k p) atTop (𝓝 (V p))) :
    Integrable V P ∧ Tendsto (fun k => ∫ p, U k p ∂P) atTop (𝓝 (∫ p, V p ∂P)) := by
  have hm := fun k => (hi k).1
  refine ⟨hd.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,
    tendsto_integral_of_dominated_convergence _ hm hd (fun k => hb.mono fun _ h => h k) hl⟩
  filter_upwards [hb,hl] with p h hl'
  exact le_of_tendsto hl'.norm (Eventually.of_forall h)

structure Approx (R : ℕ → ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Prop where
  good : ∀ n, Good (R n)
  limit : Good K
  pt : ∀ y z, Tendsto (fun n => R n y z) atTop (𝓝 (K y z))

theorem Approx.q (ht : Approx R K) (hh : 0 < h) (k x : ℝ) (ρ : FiniteMeasure ℝ) :
    Tendsto (fun n => Q h k x (R n) ρ) atTop (𝓝 (Q h k x K ρ)) := by
  obtain ⟨A,hA,hw⟩ := (weight_jet hh k x).2.2
  refine tendsto_integral_of_dominated_convergence (fun _ => A*A)
    (fun n => (weighted_integrable hh k x (ht.good n) ρ).1) (integrable_const _) ?_
    (Eventually.of_forall fun p => (ht.pt p.1 p.2).const_mul _)
  intro n
  filter_upwards with p
  simp only [weightedKernel,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) ((ht.good n).2 _ _)).trans
    (mul_le_mul (hw _).1 (hw _).1 (norm_nonneg _) hA)

theorem Approx.s (ht : Approx R K) (hh : 0 < h) (c k x : ℝ) (ρ : FiniteMeasure ℝ) (y : ℝ) :
    Tendsto (fun n => cross c h k x (R n) ρ y) atTop (𝓝 (cross c h k x K ρ y)) := by
  let ν := law c h k x ρ
  have : IsFiniteMeasure ν := weightedLaw_finite c h k x hh _
  let s := shapeCoordinate c h x y
  have hg (n) := (ht.good n).lift c h x
  have hl : Tendsto (fun n => lin ν (fun t => lift c h x (R n) t s)) atTop
      (𝓝 (lin ν (fun t => lift c h x K t s))) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((hg n).1.comp (measurable_id.prodMk (measurable_const (a := s)))).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun t => (hg n).2 t s)
      (Eventually.of_forall fun t => ht.pt _ _)
  have hr : Tendsto (fun n => lin ν (lift c h x (R n) s)) atTop (𝓝 (lin ν (lift c h x K s))) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((hg n).1.comp ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun t => (hg n).2 s t)
      (Eventually.of_forall fun t => ht.pt _ _)
  exact hl.add hr

theorem Approx.v (ht : Approx R K) (hh : 0 < h) (c k x : ℝ) (B : ℝ → ℝ)
    (i : Fin 4) (ρ : FiniteMeasure ℝ) :
    Tendsto (fun n => NG.shapeValue B i c h k x (R n) ρ) atTop
      (𝓝 (NG.shapeValue B i c h k x K ρ)) := by
  let f := fun q : ℝ => coordinateTests B (Z h k x ρ) (L c h k x ρ) q i
  have hf : Continuous f := by
    fin_cases i <;> simp [f,coordinateTests] <;> fun_prop
  exact (hf.tendsto _).comp (ht.q hh k x ρ)

set_option maxHeartbeats 900000 in
theorem Approx.noise (ht : Approx R K) (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (hc : 0 < c) (hh : 0 < h) (hz : 0 < Z h k x ρ) (y : ℝ) (i : Fin 4) :
    let B := Bsharp x₀ β p
    Tendsto (fun n => NG.rightSecond (NG.shapeValue B i c h k x (R n)) ρ y) atTop
       (𝓝 (NG.rightSecond (NG.shapeValue B i c h k x K) ρ y)) := by
  intro B
  let f := fun t : ℝ × ℝ × ℝ => (weight h k x y)^2 *
    curveSecond B (Z h k x ρ) (L c h k x ρ) t.1 (originalG (shapeCoordinate c h x y))
      t.2.1 t.2.2 0 i
  have hf : Continuous f := by
    fin_cases i <;> simp only [f,curveSecond] <;> simp <;> fun_prop
  unfold B
  simp_rw [fun n => atom_second hx hβ p hc hh (ht.good n) hz y i,
    atom_second hx hβ p hc hh ht.limit hz y i]
  have hlim := (hf.tendsto (Q h k x K ρ, cross c h k x K ρ y, K y y)).comp ((ht.q hh k x ρ).prodMk_nhds
    ((ht.s hh c k x ρ y).prodMk_nhds (ht.pt y y)))
  exact hlim

end Unified.NGL
