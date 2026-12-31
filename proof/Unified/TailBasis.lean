import Mathlib.Analysis.InnerProductSpace.l2Space
import Unified.TailVector
import Unified.TailMax
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open scoped InnerProductSpace
variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (b : HilbertBasis ι ℝ E) {r T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ → E}

def Pred (F : Filtration ℝ≥0 m) (H : ℝ≥0 → Ω → ℝ → E) :=
  Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2)

def clock (a : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :=
  ∫⁻ s in Ioc (r:ℝ) T, ∫⁻ y : ℝ, ‖H s.toNNReal ω y‖ₑ ^ a

def component (H : ℝ≥0 → Ω → ℝ → E) (i : ι) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  ⟪b i,H s ω y⟫_ℝ

def project (u : Finset ι) (H : ℝ≥0 → Ω → ℝ → E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    EuclideanSpace ℝ u := WithLp.toLp 2 fun i => component b H i.val s ω y

def resid (u : Finset ι) (x : E) :=
  Real.sqrt (‖x‖^2 - ∑ i ∈ u, ⟪b i,x⟫_ℝ ^ 2)

def remField (u : Finset ι) (H : ℝ≥0 → Ω → ℝ → E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  resid b u (H s ω y)

theorem Pred.comp {E' : Type*} [MeasurableSpace E'] {f : E → E'} (h : Pred F H)
    (hf : Measurable f) : Pred F (fun s ω y => f (H s ω y)) := Measurable.comp hf h

theorem Pred.meas (h : Pred F H) :
    Measurable (fun p : Ω × ℝ × ℝ => H p.2.1.toNNReal p.1 p.2.2) := by
  have hm := Measurable.mono h (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  exact hm.comp (((measurable_real_toNNReal.comp measurable_snd.fst).prodMk
    measurable_fst).prodMk measurable_snd.snd)

theorem Pred.clock (h : Pred F H) (a : ℝ) (r T : ℝ≥0) :
    Measurable (Tail.clock a r T H) := by
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ => ‖H p.1.2.toNNReal p.1.1 p.2‖ₑ ^ a) :=
    ((h.meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).eNorm).pow_const _
  exact hm.lintegral_prod_right'.lintegral_prod_right'

theorem component_pred (h : Pred F H) (i : ι) :
    SheTheorem.PredictableField F (component b H i) :=
  h.comp (f := fun x => ⟪b i,x⟫_ℝ) (by fun_prop)

theorem bessel (u : Finset ι) (x : E) :
    ∑ i ∈ u, ⟪b i,x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using
    (Orthonormal.sum_inner_products_le (s := u) x b.orthonormal)

theorem resid_le (u : Finset ι) (x : E) : ‖resid b u x‖ ≤ ‖x‖ := by
  rw [resid,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,sub_le_self _ (by positivity)⟩)

theorem resid_tendsto (x : E) : Tendsto (fun u => resid b u x) atTop (𝓝 0) := by
  have hh : Tendsto (fun u : Finset ι => ∑ i ∈ u, ⟪b i,x⟫_ℝ ^ 2) atTop (𝓝 (‖x‖^2)) := by
    change HasSum (fun i => ⟪b i,x⟫_ℝ ^ 2) (‖x‖^2)
    simpa only [HasSum,Real.norm_eq_abs,sq_abs] using b.hasSum_norm_inner_sq x
  have ht := ((tendsto_const_nhds (x := ‖x‖^2)).sub hh).sqrt
  rw [sub_self,Real.sqrt_zero] at ht
  exact ht

theorem project_sq (u : Finset ι) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖project b u H s ω y‖^2 = ∑ i ∈ u, ⟪b i,H s ω y⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_finset_coe (fun i => ⟪b i,H s ω y⟫_ℝ ^ 2) u

theorem project_le (u : Finset ι) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖project b u H s ω y‖ ≤ ‖H s ω y‖ :=
  le_of_sq_le_sq ((project_sq b u s ω y).trans_le (bessel b u _)) (norm_nonneg _)

theorem project_disjoint {u v : Finset ι} (hd : Disjoint u v) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖project b v H s ω y‖ ≤ ‖remField b u H s ω y‖ := by
  classical
  unfold remField resid
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.le_sqrt (norm_nonneg _)
    (sub_nonneg.mpr (bessel b u _)),project_sq,le_sub_iff_add_le,add_comm,← Finset.sum_union hd]
  exact bessel b _ _

end Unified.Tail
