import Unified.Theory13.Mass
import Unified.Theory13.Compensation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Theory13

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {dt : Measure ℝ≥0} [IsFiniteMeasure dt] {K : Measure ℝ}
  {D : Finset ℤ} {l α R b : ℝ} {e f : ℤ → ℝ}
  {N : ℤ → Ω → Measure Point} {w : ℝ≥0 × Ω → ℤ → ℝ} {V : Ω → ℤ → ℝ}

def rate (l α : ℝ) (e : ℤ → ℝ) (w : ℝ≥0 × Ω → ℤ → ℝ) (i : ℤ) (p : ℝ≥0 × Ω) :=
  l * e i * (w p i) ^ α

def jump (N : ℤ → Ω → Measure Point) (q : ℤ → ℝ≥0 × Ω → ℝ) (i : ℤ) (ω : Ω) :=
  (raw (N i) (accepted (q i)) ω).toReal

/-- Integrability here is in time, for one sample path.
Zero extension is essential at each missing neighbour. -/
theorem heat_integrable (hl : 0 < l)
    (hw : ∀ i ∈ D, Measurable[F.predictable] (fun p => w p i))
    (hp : ∀ p, ∀ i ∈ D, 0 ≤ w p i) (hb : ∀ p, mass D l (w p) ≤ R)
    (ω : Ω) (i : ℤ) (hi : i ∈ D) :
    Integrable (fun s => heat D l (w (s,ω)) i) dt := by
  have hw' (j : ℤ) (hj : j ∈ D) : Measurable (fun p => w p j) :=
    (hw j hj).mono (measurableSpace_le_predictable_of_measurableSet
      (fun _ h => (measurableSet_singleton _).prod (F.le _ _ h))
      (fun _ _ h => measurableSet_Ioi.prod (F.le _ _ h))) le_rfl
  have h (j : ℤ) (hj : j ∈ D) : Integrable (fun s => w (s,ω) j) dt := by
    refine (integrable_const (μ := dt) (R / l)).mono'
      ((hw' j hj).comp measurable_prodMk_right).aestronglyMeasurable ?_
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_of_nonneg (hp (s,ω) j hj)]
    exact coordinate hl (hp _) (hb _) hj
  have h' (j : ℤ) : Integrable (fun s => ext0 D (w (s,ω)) j) dt := by
    by_cases hj : j ∈ D
    · simpa [ext0, hj] using h j hj
    · simp [ext0, hj]
  exact (((h' (i - 1)).add (h' (i + 1))).sub ((h i hi).const_mul 2)).div_const _

/-- Pathwise coordinate equations of the stopped chain, in integrated form.
w is the left state on (0,τ] and zero afterwards. The time integral
uses its left version throughout. V is the post-jump terminal state. -/
def Dynamics (D : Finset ℤ) (l α b : ℝ) (e f : ℤ → ℝ)
    (dt : Measure ℝ≥0) (N : ℤ → Ω → Measure Point)
    (w : ℝ≥0 × Ω → ℤ → ℝ) (V : Ω → ℤ → ℝ) (ω : Ω) : Prop :=
  ∀ i ∈ D, V ω i = f i + (∫ s, heat D l (w (s,ω)) i ∂dt) -
    (∫ s, b * e i * (w (s,ω) i) ^ α ∂dt) +
    jump N (rate l α e w) i ω / l

theorem path_balance (hl : 0 < l)
    (hw : ∀ i ∈ D, Measurable[F.predictable] (fun p => w p i))
    (hp : ∀ p, ∀ i ∈ D, 0 ≤ w p i) (hb : ∀ p, mass D l (w p) ≤ R)
    {ω : Ω} (hd : Dynamics D l α b e f dt N w V ω) :
    mass D l (V ω) ≤ mass D l f + (∑ i ∈ D, jump N (rate l α e w) i ω) -
      (∑ i ∈ D, loss dt b (rate l α e w i) ω) := by
  have hheat : (∑ i ∈ D, ∫ s, heat D l (w (s,ω)) i ∂dt) ≤ 0 := by
    rw [← integral_finsetSum D (f := fun i s => heat D l (w (s,ω)) i)
      (heat_integrable hl hw hp hb ω)]
    exact integral_nonpos fun s => heat_nonpos D l (hp (s,ω))
  have hscale (i : ℤ) : loss dt b (rate l α e w i) ω =
      l * ∫ s, b * e i * (w (s,ω) i) ^ α ∂dt := by
    rw [← integral_const_mul]
    unfold loss rate
    exact integral_congr_ae (ae_of_all _ fun s => by ring)
  unfold Dynamics at hd
  have eq := Finset.sum_congr (show D = D from rfl) hd
  unfold mass
  rw [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div]
  simp_rw [hscale]
  rw [← Finset.mul_sum, mul_add, mul_div_cancel₀ _ hl.ne', mul_sub, mul_add]
  linarith [mul_nonpos_of_nonneg_of_nonpos hl.le hheat]

/-- Fixed-cutoff stopped mass estimate from the coordinate equations
and the predictable compensator. No square moment is imposed. -/
theorem stopped_mean (hl : 0 < l) (ha : 1 < α)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hN : ∀ i ∈ D, HasCompensator P F dt K (N i))
    (hk : Integrable (fun z : ℝ => z) K) (hz : ∀ᵐ z ∂K, 0 ≤ z)
    (hm : b = ∫ z, z ∂K)
    (hw : ∀ i ∈ D, Measurable[F.predictable] (fun p => w p i))
    (hp : ∀ p, ∀ i ∈ D, 0 ≤ w p i) (hb : ∀ p, mass D l (w p) ≤ R)
    (hd : ∀ᵐ ω ∂P, Dynamics D l α b e f dt N w V ω)
    (hv : AEStronglyMeasurable (fun ω => mass D l (V ω)) P)
    (hn : ∀ᵐ ω ∂P, ∀ i ∈ D, 0 ≤ V ω i) :
    Integrable (fun ω => mass D l (V ω)) P ∧
      (∫ ω, mass D l (V ω) ∂P) ≤ mass D l f := by
  let q := rate l α e w
  have hq (i) (hi : i ∈ D) : Measurable[F.predictable] (q i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const.mul ((hw i hi).pow_const α)
  have hcomp (i) (hi : i ∈ D) := compensate (hN i hi) hk hz hm (hq i hi)
    (fun p => threshold hl ha (hp p) (hb p) hi (he i hi))
  have hj (i) (hi : i ∈ D) : Integrable (jump N q i) P := (hcomp i hi).2.1
  have hA (i) (hi : i ∈ D) : Integrable (loss dt b (q i)) P := (hcomp i hi).2.2.1
  refine mean_of_balance hv ?_ (integrable_finsetSum D hj)
    (integrable_finsetSum D (f := fun i => loss dt b (q i)) hA) ?_ ?_
  · filter_upwards [hn] with ω hω
    exact mul_nonneg hl.le (Finset.sum_nonneg hω)
  · rw [integral_finsetSum D hj, integral_finsetSum D (f := fun i => loss dt b (q i)) hA]
    exact Finset.sum_congr rfl fun i hi => (hcomp i hi).2.2.2
  · exact hd.mono fun _ h => path_balance hl hw hp hb h

#print axioms path_balance
#print axioms stopped_mean
end Unified.Theory13
