import Group12Main.SumMoments
/- Independence on the two factors lets us test the product martingale
   against any event in their joint past, one section at a time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Branching
universe v w
variable {Ω : Type v} {Δ : Type w} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {X : Paths.Process Ω} {Y : Paths.Process Δ} {μ ν δ : FM}
    {u : Paths.Field Ω} {v : Paths.Field Δ} {p : Parameters} {a j q γ : ℝ} {i : Option Stable.Index}


variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem multiply_past {s : ℝ≥0} {A : Set (Ω × Δ)}
    (hA : MeasurableSet[(jointF F G) s] A)
    {f g : Ω → ℝ} {b c : Δ → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hb : Integrable b Q) (hc : Integrable c Q)
    (e : ∀ E : Set Ω, MeasurableSet[F s] E → (∫ x in E, f x ∂P) = ∫ x in E, g x ∂P)
    (d : ∀ E : Set Δ, MeasurableSet[G s] E → (∫ y in E, b y ∂Q) = ∫ y in E, c y ∂Q) :
    (∫ z in A, f z.1 * b z.2 ∂P.prod Q) = ∫ z in A, g z.1 * c z.2 ∂P.prod Q := by
  have ma : MeasurableSet A := (jointF F G).le _ _ hA
  have right (x : Ω) (b : Δ → ℝ) :
      (∫ y, A.indicator (fun z => f z.1 * b z.2) (x,y) ∂Q) =
        f x * ∫ y in Prod.mk x ⁻¹' A, b y ∂Q := by
    rw [← integral_indicator (ma.preimage measurable_prodMk_left), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by
      by_cases h : (x,y) ∈ A <;> simp [Set.indicator,h])
  have left (y : Δ) (b : Ω → ℝ) :
      (∫ x, A.indicator (fun z => b z.1 * c z.2) (x,y) ∂P) =
        (∫ x in (fun x => (x,y)) ⁻¹' A, b x ∂P) * c y := by
    rw [← integral_indicator (ma.preimage measurable_prodMk_right),← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => by
      by_cases h : (x,y) ∈ A <;> simp [Set.indicator,h])
  have secR (x : Ω) : MeasurableSet[G s] (Prod.mk x ⁻¹' A) :=
    hA.preimage (show Measurable[G s,(F s).prod (G s)] (Prod.mk x) from measurable_prodMk_left)
  have secL (y : Δ) : MeasurableSet[F s] ((fun x => (x,y)) ⁻¹' A) :=
    hA.preimage (show Measurable[F s,(F s).prod (G s)] (fun x => (x,y)) from measurable_prodMk_right)
  rw [← integral_indicator ma,← integral_indicator ma]
  trans ∫ z, A.indicator (fun z => f z.1 * c z.2) z ∂P.prod Q
  · rw [integral_prod _ ((hf.mul_prod hb).indicator ma),
      integral_prod _ ((hf.mul_prod hc).indicator ma)]
    exact integral_congr_ae (.of_forall fun x => by
      dsimp only
      rw [right,right,d _ (secR x)])
  · rw [integral_prod_symm _ ((hf.mul_prod hc).indicator ma),
      integral_prod_symm _ ((hg.mul_prod hc).indicator ma)]
    exact integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [left,left,e _ (secL y)])

theorem spatial_slices [F.IsComplete P] [F.IsRightContinuous]
    (h : Evolution p P F (fun _ => μ) X u)
    (f : Probe) {r : ℝ} {t : ℝ≥0} (ht : (t:ℝ) < r) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂Occup.times t, Integrable (fun y =>
      (f.flow (r - (s.toNNReal:ℝ))).f y ^ p.a * (u s.toNNReal ω y : ℝ)^p.j) volume := by
  have he := (source_integrable h f ht).prod_right_ae
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)

theorem price_linear (hj : p.j = 1) (f : Probe) (r : ℝ) (s : ℝ≥0) (z : Ω × Δ)
    (hi : Integrable (fun y =>
      (f.flow (r - (s:ℝ))).f y ^ p.a * (u s z.1 y : ℝ)^p.j) volume)
    (hi' : Integrable (fun y =>
      (f.flow (r - (s:ℝ))).f y ^ p.a * (v s z.2 y : ℝ)^p.j) volume) :
    Resolve.price (plusU u v) p.a p.j f r s z =
      Resolve.price u p.a p.j f r s z.1 + Resolve.price v p.a p.j f r s z.2 := by
  unfold Resolve.price
  rw [← integral_add hi hi']
  simp only [plusU,NNReal.coe_add,hj,Real.rpow_one,mul_add]

theorem probe_linear (f : Probe) (μ ν : FM) : f.test (μ+ν) = f.test μ * f.test ν := by
  simp only [Probe.test,Gaussian.pair,FiniteMeasure.toMeasure_add,
    integral_add_measure (f.f.integrable μ.toMeasure) (f.f.integrable ν.toMeasure),
    neg_add,Real.exp_add]

end SHEUnified.Group12.Branching
end

#print axioms SHEUnified.Group12.Branching.multiply_past
#print axioms SHEUnified.Group12.Branching.spatial_slices
#print axioms SHEUnified.Group12.Branching.price_linear
#print axioms SHEUnified.Group12.Branching.probe_linear
