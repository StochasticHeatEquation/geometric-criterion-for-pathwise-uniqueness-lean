import L14Term.Tail
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal
namespace SHEUnified.L14Term
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {i : Option Stable.Index} {α γ : ℝ} {μ ν : FM}
    {x u : ℕ → ProbabilityMeasure FM} {X U : ProbabilityMeasure FM} {q : ℕ → Coupling}


local notation "mom" => Unified.Local17.Physical.moment
set_option maxHeartbeats 180000

variable {D : ℝ}


theorem heat_gap_cont (hd : 0 < D) :
    Continuous (fun z : FM × FM => mom z.1 D - mom z.2 D) := by
  let C := (Real.sqrt (2*Real.pi*D))⁻¹
  have b (x : ℝ) : heatKernel D x ≤ C := by
    rw [heatKernel,ite_eq_left hd]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have w : ∀ x y, dist (heatKernel D x) (heatKernel D y) ≤ C := by
    intro x y
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [b x,b y,heatKernel_nonneg D x,heatKernel_nonneg D y]
  exact readGap_cont (BoundedContinuousFunction.mkOfBound
    ⟨heatKernel D,continuous_heatKernel hd⟩ C w)

theorem occasional (hx : Tendsto x atTop (𝓝 X)) (hu : Tendsto u atTop (𝓝 U))
    {E : Set (FM × FM)} (he : IsOpen E) {A : ℝ} (ha : 0 ≤ A)
    (st : ∃ᶠ n in atTop, ∃ p, Connects (x n) (u n) p ∧ p.toMeasure.real E ≤ A) :
    ∃ p, Connects X U p ∧ p.toMeasure.real E ≤ A := by
  obtain ⟨ψ,hψ,hw⟩ := frequently_iff_seq_forall.mp st
  choose q links price using hw
  obtain ⟨p,lim,cp⟩ := joint_limit (q:=q)
    (hx.comp hψ) (hu.comp hψ) links
  refine ⟨p,cp,ENNReal.toReal_le_of_le_ofReal ha ?_⟩
  exact limit_open lim he (.of_forall fun n =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha).mpr (price n))

def diagonal (i : Option Stable.Index) (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (D : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ ∀ x y : FM,
  x ≠ 0 → y ≠ 0 → mom y 4 < 1 → mom y 4 < r → mom y 4 ^ (1/4:ℝ) < mom x 4 →
    ∃ᶠ n in atTop, ∃ p, Connects (finite i hg (x+y) n) (finite i hg x n) p ∧
      p.toMeasure.real {z | a * mom y 4 < mom z.1 D - mom z.2 D} ≤ a

def relativePrice (K : Law) (D : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ ∀ x y : FM,
  x ≠ 0 → y ≠ 0 → mom y 4 < 1 → mom y 4 < r → mom y 4 ^ (1/4:ℝ) < mom x 4 →
    ∃ p : Measure (FM × FM), IsProbabilityMeasure p ∧
      p.map Prod.fst = K 1 (x+y) ∧ p.map Prod.snd = K 1 x ∧
      (∀ᵐ z ∂p, z ∈ ordered) ∧
      p.real {z | a * mom y 4 < mom z.1 D - mom z.2 D} ≤ a

theorem price_from_finite (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hd : 0 < D) (h : diagonal i hg D) :
    relativePrice (orderedKernel.{0} i hg) D := by
  intro a ha
  obtain ⟨r,hr,f⟩ := h a ha
  refine ⟨r,hr,?_⟩
  intro x y nx ny y1 yr large
  obtain ⟨p,⟨ex,eu,ord⟩,low⟩ := occasional (finite_tendsto hg (x+y)) (finite_tendsto hg x)
    (isOpen_lt continuous_const (heat_gap_cont hd)) ha.le (f x y nx ny y1 yr large)
  exact ⟨p.toMeasure,inferInstance,congrArg ProbabilityMeasure.toMeasure ex,
      congrArg ProbabilityMeasure.toMeasure eu,ord,low⟩

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.occasional
#print axioms SHEUnified.L14Term.price_from_finite
