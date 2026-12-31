import DotBias6.ActualPrefix
open MeasureTheory ProbabilityTheory Set Filter Topology Real SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable Unified.Stable.Laplace Unified.BridgeScale
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d c : ℝ} {s t T : ℝ≥0} {B : Set Ω}
  [F.IsComplete P] [F.IsRightContinuous]

def readPath (T : ℝ≥0) (X : Paths.Process Ω) : Paths.Process Ω := fun r => X (min r T)

def readField (T : ℝ≥0) (u : Paths.Field Ω) : Paths.Field Ω :=
  fun r w z => if r ≤ T then u r w z else 0

theorem field_gap_read (A : Set ℝ) (ξ γ : ℝ) (u v : Paths.Field Ω) (T : ℝ≥0)
    (z : Ω × Point) :
    gapMark A ξ γ (readField T u) (readField T v) z =
      (gapMark A ξ γ u v - (futureSet T univ).indicator (gapMark A ξ γ u v)) z := by
  by_cases ht : z.2.1 ≤ T
  · simp [gapMark,futureSet,regularGap,readField,ht,ht.not_gt]
  · simp [gapMark,futureSet,regularGap,readField,ht,lt_of_not_ge ht]

theorem read_noise (X Y : Paths.Process Ω) (μ ν : FiniteMeasure ℝ) (T : ℝ≥0) :
    gapNoise (readPath T X) (readPath T Y) μ ν =
    gapNoise X Y μ ν - (fun t w => gapNoise X Y μ ν t w - gapNoise X Y μ ν (min T t) w) := by
  funext t w
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_cancel,min_comm T t]
  rfl

theorem read_gap_equation
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    Compensated D (driver (positiveGap A ξ γ (readField T u) (readField T v)))
      (gapNoise (readPath T X) (readPath T Y) μ ν) := by
  have hi := gap_equation_l28 hA hx hy
  have hu : Compensated D (gapMark A ξ γ (readField T u) (readField T v))
      (gapNoise (readPath T X) (readPath T Y) μ ν) := by
    rw [read_noise,funext (field_gap_read A ξ γ u v T)]
    exact hi.sub (hi.after T)
  have ha := observed_pred hx.paths.predictable
  have hb := observed_pred hy.paths.predictable
  have mp : Measurable (fun z : Ω × Point => z.2.1) := measurable_snd.fst
  let E := {z : Ω × Point | z.2.1 ≤ T ∧ observed u z < observed v z}
  have hm : MeasurableSet E := (measurableSet_le mp (measurable_const (a := T))).inter
    (measurableSet_lt ha.measurable hb.measurable)
  have he : ∀ᵐ z ∂P.prod (intensity a), z ∉ E := by
    apply (Measure.ae_prod_iff_ae_ae hm.compl).mpr
    filter_upwards [current_through hx.paths hy.paths ho] with ω hw
    apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm.compl)).mpr
    filter_upwards [nnreal_time (R := fun s => s ≤ T → ∀ᵐ y ∂volume, v s ω y ≤ u s ω y) hw] with s hx'
    by_cases h : s ≤ T
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hx' h)] with p hp'
      exact fun h' => (NNReal.coe_le_coe.mpr hp').not_gt h'.2
    · exact ae_of_all _ fun p h' => h h'.1
  apply hu.congr_field
  · have eq : driver (positiveGap A ξ γ (readField T u) (readField T v)) =
        fun z => max (gapMark A ξ γ (readField T u) (readField T v) z) 0 := by
      funext z
      simp only [driver,positiveGap,max_mul_of_nonneg _ _ (le_max_right _ (0:ℝ)),zero_mul,gapMark]
    rw [eq]
    exact Measurable.max hu.predictable measurable_const
  · filter_upwards [he] with z hz
    by_cases ht : z.2.1 ≤ T
    · have hk : observed v z ≤ observed u z := le_of_not_gt fun h => hz ⟨ht,h⟩
      have hn : 0 ≤ regularGap A ξ γ u v z.1 z.2.1 z.2.2.1 :=
        (shifted_increment A z.2.2.1 hξ hγ hg hk).1
      unfold regularGap at hn
      simp only [driver,positiveGap,gapMark,regularGap,readField,ite_eq_left ht,max_eq_left hn]
    · simp [driver,positiveGap,gapMark,regularGap,readField,ht]

#print axioms read_gap_equation
end DotBias6
