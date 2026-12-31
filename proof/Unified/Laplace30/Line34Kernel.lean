import Unified.Laplace30.Line34Differentiate

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 75000
set_option maxRecDepth 1500
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}

open Metric

def integrand34 (T : ℝ≥0) (g : ScalarField Ω) (p : ℝ × ℝ) :=
  whiteWeight (fun v => freeImpulse T v.1 v.2 p) g

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem integrand_pred (p : ℝ × ℝ) (T : ℝ≥0) (h : PredictableField F g) :
    PredictableField F (integrand34 T g p) := by
  unfold integrand34
  refine white_pred ?_ h
  have hq : Measurable (fun v : ℝ × ℝ => p + (-v.1,(0:ℝ))) :=
    measurable_const.add (measurable_fst.neg.prodMk measurable_const)
  have hk := heatMeas.comp (hq.fst.prodMk (hq.snd.sub measurable_snd))
  unfold freeImpulse Set.indicator
  apply Measurable.ite (hq (slab_measurable T)) _ measurable_const
  simpa only [Function.comp_def,Pi.sub_apply] using hk

omit m in
theorem integrand_bind (T : ℝ≥0) (b : Local16.Strong.Fixed δ.val) (γ : ℝ)
    (f : ScalarField Ω) (p : ℝ × ℝ) :
    integrand34 T (DC30.coef T b.A b.ξ γ id f) p =
      bindRow (freeImpulse T) p (emit b.A b.ξ γ loc (frame T f)) := by
  funext t ω y
  simp [integrand34,whiteWeight,DC30.coef,response,bindRow,emit,loc,frame_value,window]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem integrand_approx (ht : 0 < T) (h : PredictableField F g)
    (i : MemLp (Theory12.plain g) 2 (baseMeasure P)) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
    ∃ (x : Lp ℝ 2 (baseMeasure P)) (u : ℕ → Lp ℝ 2 (baseMeasure P)),
      (⇑x =ᵐ[baseMeasure P] Theory12.plain (integrand34 T g p)) ∧ Tendsto u atTop (𝓝 x) ∧
      ∀ n, ⇑(u n) =ᵐ[baseMeasure P] fun z =>
        ⨍ q in closedBall p (Past.radius n), Theory12.plain (integrand34 T g q) z := by
  let : SigmaFinite clockMeasure :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hm : Measurable (Theory12.plain g) := by
    have ha : Measurable (fun z : (Ω × ℝ≥0) × ℝ => (z.1.1,z.1.2,z.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    unfold Theory12.plain
    simpa only [Function.comp_def,vecTest] using (vec_meas (H:=g) h).comp ha
  have hv := free_rows (show 0 < (T:ℝ) by exact_mod_cast ht)
    (s:=fun z : (Ω × ℝ≥0) × ℝ => (z.1.2:ℝ))
    (measurable_coe_nnreal_real.comp measurable_fst.snd) measurable_snd hm i
  have hh := section_approx (baseMeasure P) _ (hv.1.comp measurable_swap)
    (Measure.measurePreserving_swap.integrable_comp_of_integrable hv.2)
  unfold Theory12.plain integrand34 whiteWeight
  simpa only [Theory12.plain,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using hh

theorem agree_kernel (s : ℝ≥0) (y : ℝ) {p : ℝ × ℝ} (hp : p ∈ slab T) :
    freeImpulse T s y p =
      if (s:ℝ) < p.1 ∧ p.1 < T then heatKernel (p.1 - s) (y - p.2) else 0 := by
  have h : p.1 + -(s:ℝ) < T := lt_of_le_of_lt
    (add_le_of_nonpos_right (neg_nonpos.mpr s.coe_nonneg)) hp.1.2
  rw [← sub_eq_add_neg] at h
  simp only [freeImpulse,Set.indicator,slab,mem_prod,mem_Ioo,Prod.fst_add,Prod.snd_add,
    mem_univ,and_true,sub_pos,h,hp.1.2,add_zero,← sub_eq_add_neg]
  rw [← neg_sub p.2 y,heatKernel_neg]

end Unified.Laplace30.DualOrder.Line34
end
