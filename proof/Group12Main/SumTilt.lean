import Group12Main.SumPast
/- Exact sum law at the critical value j = 1. -/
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
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]

theorem charge_sum (hj : p.j = 1)
    (hx : Evolution p P F (fun _ => μ) X u) (hy : Evolution p Q G (fun _ => ν) Y v)
    (f : Probe) {r : ℝ} {t : ℝ≥0} (ht : (t:ℝ) < r) :
    ∀ᵐ z ∂P.prod Q, Resolve.charge (plusU u v) p.a p.j f r t z =
      Resolve.charge u p.a p.j f r t z.1 + Resolve.charge v p.a p.j f r t z.2 := by
  have li := price_integrable hx.paths p.ha p.hj p.hjq.le (laplace_data hx).moments f ht
  have ri := price_integrable hy.paths p.ha p.hj p.hjq.le (laplace_data hy).moments f ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae li.prod_left_ae,
    Measure.quasiMeasurePreserving_snd.ae ri.prod_left_ae,
    Measure.quasiMeasurePreserving_fst.ae (spatial_slices hx f ht),
    Measure.quasiMeasurePreserving_snd.ae (spatial_slices hy f ht)] with z lx ly sx sy
  unfold Resolve.charge
  simp only [Function.uncurry_apply_pair] at lx ly
  rw [← integral_add lx ly]
  apply integral_congr_ae
  filter_upwards [sx,sy] with s ex ey using price_linear hj f r s.toNNReal z ex ey

theorem tilt_sum (hj : p.j = 1)
    (hx : Evolution p P F (fun _ => μ) X u) (hy : Evolution p Q G (fun _ => ν) Y v)
    (f : Probe) {r : ℝ} {t : ℝ≥0} (ht : (t:ℝ) < r) :
    ∀ᵐ z ∂P.prod Q, tilt (plusX X Y) (plusU u v) p.a p.j f r t z =
      tilt X u p.a p.j f r t z.1 * tilt Y v p.a p.j f r t z.2 := by
  filter_upwards [charge_sum hj hx hy f ht] with z e
  simp only [tilt,plusX,probe_linear,e,neg_add,Real.exp_add]
  ring

theorem tilt_equation_sum (hj : p.j = 1)
    (hx : Evolution p P F (fun _ => μ) X u) (hy : Evolution p Q G (fun _ => ν) Y v) :
    TiltEquation (P.prod Q) (jointF F G) (plusX X Y) (plusU u v) p.a p.j := by
  intro f r s t st ht A ma
  have hs : (s:ℝ) < r := lt_of_le_of_lt (NNReal.coe_le_coe.mpr st) ht
  rw [integral_congr_ae (ae_restrict_of_ae (tilt_sum hj hx hy f ht)),
    integral_congr_ae (ae_restrict_of_ae (tilt_sum hj hx hy f hs))]
  exact multiply_past ma (Untilt.tilt_int hx.paths _ _ _ _) (Untilt.tilt_int hx.paths _ _ _ _)
    (Untilt.tilt_int hy.paths _ _ _ _) (Untilt.tilt_int hy.paths _ _ _ _)
    (hx.tilt f r s t st ht) (hy.tilt f r s t st ht)

theorem sum_data (hj : p.j = 1)
    (hx : Evolution p P F (fun _ => μ) X u) (hy : Evolution p Q G (fun _ => ν) Y v) :
    LaplaceData p (P.prod Q) (jointF F G) (μ+ν) (plusX X Y) (plusU u v) :=
  ⟨sum_paths hx.paths hy.paths,sum_fixed hx.fixed hy.fixed,tilt_equation_sum hj hx hy,
    sum_moments (zero_le_one.trans (p.hj.trans p.hjq.le)) hx.paths.predictable hy.paths.predictable
      (laplace_data hx).moments (laplace_data hy).moments⟩
end SHEUnified.Group12.Branching
end

#print axioms SHEUnified.Group12.Branching.tilt_equation_sum
#print axioms SHEUnified.Group12.Branching.sum_data
