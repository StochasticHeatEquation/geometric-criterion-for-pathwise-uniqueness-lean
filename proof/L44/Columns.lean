import L44.RawVector

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

def realPoint (p : ST) : ℝ × ℝ := (p.1,p.2)

theorem strip_ae {R : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂Clock.spaceTime T, R z) :
    ∀ᵐ z ∂box T univ, R (realPoint z) := by
  have hm : Measurable (Prod.map NNReal.toReal (id : ℝ → ℝ)) :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  rw [← real_time_strip] at h
  exact ae_of_ae_map hm.aemeasurable h

theorem volume_ae {R : ℝ × ℝ → Prop} (T : ℝ≥0) (h : ∀ᵐ z ∂volume, R z) :
    ∀ᵐ z ∂box T univ, R (realPoint z) := by
  apply strip_ae
  rw [spaceTime_eq]
  exact ae_restrict_of_ae h

theorem slab_spread (K : RowK) (x : ST) {z : ST} (hz : z.1 < T) :
    slab K T x (realPoint z) = spread K 0 x z := by
  by_cases h : x.1 < z.1
  · simp [slab,realPoint,spread,elapsed,h,hz]
  simp [slab,realPoint,spread,elapsed,h]

def columns {α : Type*} [MeasurableSpace α] (A : Heat) (T : ℝ≥0) (μ : Measure α)
    (j : α → ST) (f : α → ℝ) : Space :=
  ∫ p, f p • A.atom T (j p).1 (j p).2 ∂μ

theorem column_formula {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {j : α → ST} {f : α → ℝ} (hj : Measurable j) (hf : Measurable f) (hi : Integrable f μ)
    (T : ℝ≥0) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] slab K T (s,y)) :
    ∀ᵐ z ∂box T univ, columns A T μ j f (realPoint z) =
      act μ (fun x => spread K 0 (j x)) f z := by
  let X := fun p => f p • A.atom T (j p).1 (j p).2
  let V := fun p : α × (ℝ × ℝ) => f p.1 * slab K T (j p.1) p.2
  have hm : Measurable X := hf.smul ((A.meas T).comp hj)
  have hx : Integrable X μ := by
    refine (hi.norm.mul_const (heatNorm T)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    unfold X
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (A.le _ (show 0 ≤ (j p).1 from bot_le) (by simp)) (norm_nonneg _)
  have hv : Measurable V :=
    (hf.comp measurable_fst).mul ((slab_meas hk T).comp ((hj.comp measurable_fst).prodMk measurable_snd))
  have he (p : α) : (fun y => V (p,y)) =ᵐ[volume] ⇑(X p) := by
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [ha T (j p).1 (j p).2] with y hy
    simp only [V,Pi.smul_apply,smul_eq_mul,hy,Prod.mk.eta]
  filter_upwards [volume_ae T (Parametric.integral_ae hx hv he),box_strict T] with z hz ht
  refine hz.symm.trans ?_
  unfold act
  apply integral_congr_ae
  filter_upwards with p
  exact congrArg (fun y => f p * y) (slab_spread K (j p) ht)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.strip_ae
#print axioms Unified.DotTakeover.L44.column_formula
