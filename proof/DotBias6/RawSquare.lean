import DotBias6.CompensatedTail
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {N M : Measure Point} [SFinite N] [SFinite M] {f g : Point → ℝ}

def pastRaw (M : Measure Point) (g : Point → ℝ) (t : ℝ≥0) :=
  ∫ p in {p : Point | p.1 < t}, g p ∂M

def crossRaw (N M : Measure Point) (f g : Point → ℝ) :=
  ∫ p, f p * pastRaw M g p.1 ∂N

theorem cross_integrable (hf : Integrable f N) (hg : Integrable g M) :
    Integrable (fun p => f p * pastRaw M g p.1) N := by
  have h := (hf.mul_prod hg).indicator
    (measurableSet_lt measurable_snd.fst measurable_fst.fst)
  convert h.integral_prod_left using 1
  ext p
  rw [pastRaw,← integral_const_mul,← integral_indicator
    (show MeasurableSet {q : Point | q.1 < p.1} from measurableSet_lt measurable_fst measurable_const)]
  apply integral_congr_ae
  filter_upwards with q
  simp [indicator]

theorem cross_identity (hf : Integrable f N) (hg : Integrable g M) :
    (∫ p, f p ∂N) * (∫ p, g p ∂M) = crossRaw N M f g + crossRaw M N g f +
      ∫ p, f p * (∫ q in fibre p.1, g q ∂M) ∂N := by
  let u := fun p q : Point => if q.1 < p.1 then f p * g q else 0
  let v := fun p q : Point => if p.1 < q.1 then f p * g q else 0
  let d := fun p q : Point => ({q : Point | q.1 = p.1}).indicator (fun q => f p * g q) q
  have hu : Integrable (Function.uncurry u) (N.prod M) :=
    (hf.mul_prod hg).indicator (measurableSet_lt measurable_snd.fst measurable_fst.fst)
  have hv : Integrable (Function.uncurry v) (N.prod M) :=
    (hf.mul_prod hg).indicator (measurableSet_lt measurable_fst.fst measurable_snd.fst)
  have hd : Integrable (Function.uncurry d) (N.prod M) :=
    (hf.mul_prod hg).indicator (measurableSet_eq_fun measurable_snd.fst measurable_fst.fst)
  have he : (fun z : Point × Point => f z.1 * g z.2) =
      Function.uncurry u + Function.uncurry v + Function.uncurry d := by
    ext ⟨p,q⟩
    simp only [Pi.add_apply,Function.uncurry_apply_pair,u,v,d,indicator,mem_setOf_eq]
    rcases lt_trichotomy q.1 p.1 with h|h|h
    · simp [h,h.not_gt,h.ne]
    · simp [h]
    · simp [h,h.not_gt,h.ne']
  rw [← integral_prod_mul, he, integral_add' (hu.add hv) hd, integral_add' hu hv,
    integral_prod _ hu,integral_prod_symm _ hv,integral_prod _ hd]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · unfold crossRaw
    apply integral_congr_ae
    filter_upwards with p
    rw [pastRaw,← integral_const_mul,← integral_indicator
      (show MeasurableSet {q : Point | q.1 < p.1} from measurableSet_lt measurable_fst measurable_const)]
    rfl
  · unfold crossRaw
    apply integral_congr_ae
    filter_upwards with p
    rw [pastRaw,← integral_const_mul,← integral_indicator
      (show MeasurableSet {q : Point | q.1 < p.1} from measurableSet_lt measurable_fst measurable_const)]
    apply integral_congr_ae
    filter_upwards with q
    simp [indicator,v,mul_comm]
  · apply integral_congr_ae
    filter_upwards with p
    rw [← integral_const_mul,← integral_indicator
      (show MeasurableSet (fibre p.1) from measurableSet_eq_fun measurable_fst measurable_const)]
    rfl

#print axioms cross_identity
#print axioms cross_integrable
end DotBias6
