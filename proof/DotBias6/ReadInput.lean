import DotBias6.FractionInput
import DotBias6.ReadGap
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


theorem fixed_left_no_order
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P, Function.leftLim (massDifference X Y ω) t = massDifference X Y ω t := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a t)
  filter_upwards [hx.paths.cadlag,hy.paths.cadlag,mass_jumps_l28 hx,mass_jumps_l28 hy,hz]
    with ω hX hY hu hv h
  have he (p : Point) (hp : p.1 = t) : D.N ω {p} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hp) h
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [massDifference_jump hX hY ht,hu.2 t ht he,hv.2 t ht he,sub_zero]

theorem read_input
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ)) :
    GapInput D A ξ γ μ ν (readPath T X) (readPath T Y) (readField T u) (readField T v) := by
  let M := fun r w => massDifference X Y w r
  let M' := pinAt M T
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hy
  have hm : Martingale M' F P := pinAt_martingale (mass_difference_martingale_l28 hA hx hy hu hv) T
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M' r ω := by
    simpa only [M',pinAt,M,ratio,div_one] using pinAt_nonneg ho zero_lt_one
  have eq := read_gap_equation hA hξ hp.le hγ.2.le hx hy ho
  refine ⟨hm,hn,?_,?_,eq,?_,?_⟩
  · simpa only [readPath,min_eq_left (show (0:ℝ≥0) ≤ T from bot_le)] using hx.paths.initial
  · simpa only [readPath,min_eq_left (show (0:ℝ≥0) ≤ T from bot_le)] using hy.paths.initial
  · have hdiv : driver (relative A ξ γ (readPath T X) (readPath T Y) (readField T u) (readField T v)) =
        fun z => driver (positiveGap A ξ γ (readField T u) (readField T v)) z /
          (upperLeft M' (z.2.1,z.1)).toReal := by
      funext z
      unfold driver relative positiveGap
      rw [div_mul_eq_mul_div]
      rfl
    rw [hdiv]
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have mh := (upperLeft_pred (Z:=M') (F:=F) (fun r => (hm.1 r).measurable)).ennreal_toReal
    exact Measurable.div eq.predictable (mh.comp measurable_fst)
  · intro t ht
    filter_upwards [ratio_paths_l28 hx hy 1,fixed_left_no_order hx hy t ht,hn] with ω hc hf hnw
    have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
    have hl : Function.leftLim (fun r => pinAt M T r ω) t = pinAt M T t ω := by
      by_cases ht' : t ≤ T
      · rw [pinAt_left M ω ht' ht hk,pinAt_eq ht']
        exact hf
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      have he : Tendsto (fun r => pinAt M T r ω) (𝓝[<] t) (𝓝 (pinAt M T t ω)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge ht'))] with r hr
        simp only [pinAt,min_eq_right (le_of_lt hr),min_eq_right (le_of_not_ge ht')]
      exact leftLim_eq_of_tendsto he
    change (upperLeft (pinAt M T) (t,ω)).toReal = pinAt M T t ω
    rw [upperLeft_eq (Z := pinAt M T) (ω := ω) (pinAt_cadlag hk T) ht,hl,
      ENNReal.toReal_ofReal (hnw t)]

#print axioms fixed_left_no_order
#print axioms read_input
end DotBias6
