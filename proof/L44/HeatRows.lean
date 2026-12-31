import L44.TimeRows
import L44.Finite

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

open Unified.Theory10.Window (lag)
open Unified.Theory11.BandClosure (freeK free_meas)
variable {d : ℝ}

abbrev RowK := ℝ × ℝ → ℝ → ℝ
abbrev ST := ℝ≥0 × ℝ

def spread (K : RowK) (d : ℝ) (p z : ST) :=
  elapsed d p.1 z.1 * K (lag p z.1) z.2

theorem spread_meas {K : RowK} (hk : Measurable (Function.uncurry K)) (d : ℝ) :
    Measurable (Function.uncurry (spread K d)) := by
  have hm : Measurable (fun z : ST × ST => lag z.1 z.2.1) := by unfold lag; fun_prop
  apply Measurable.mul _ (hk.comp (hm.prodMk measurable_snd.snd))
  unfold elapsed
  apply Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd.fst) _ measurable_const
  fun_prop

theorem free_entry (d : ℝ) (p z : ST) :
    spread freeK d p z =
      elapsed d p.1 z.1 * heatKernel ((z.1:ℝ) - p.1) (p.2-z.2) := by
  simp only [spread,freeK,lag]
  rw [← neg_sub p.2 z.2,heatKernel_neg]

theorem elapsed_nn (d : ℝ) (s t : ℝ≥0) : 0 ≤ elapsed d s t := by
  unfold elapsed
  split
  · exact (Real.exp_pos _).le
  exact le_rfl

theorem spread_le (V : Theory10.Window) (d : ℝ) (p z : ST) :
    PosLe (spread (V.density Wiener) d p z) (spread freeK d p z) := by
  rw [free_entry]
  exact PosLe.times ⟨elapsed_nn ..,le_rfl⟩
    ⟨V.density_nonneg Wiener (lag p z.1) z.2,V.density_le Wiener (lag p z.1) z.2⟩

theorem spread_nn (d : ℝ) (p z : ST) : 0 ≤ spread freeK d p z :=
  mul_nonneg (elapsed_nn ..) (heatKernel_nonneg ..)

theorem spread_space (d : ℝ) (p : ST) (t : ℝ≥0) :
    Integrable (fun x : ℝ => spread freeK d p (t,x)) ∧
    (∫ x : ℝ, spread freeK d p (t,x)) = elapsed d p.1 t := by
  by_cases h : p.1 < t
  · have ht := sub_pos.mpr (NNReal.coe_lt_coe.mpr h)
    simp only [free_entry,integral_const_mul,integral_heatKernel_sub ht,mul_one,and_true]
    exact (integrable_heatKernel_sub ht p.2).const_mul (elapsed d p.1 t)
  simp [spread,elapsed,h]

theorem spread_prod (hd : 0 < d) (T : ℝ≥0) (p : ST) :
    Integrable (spread freeK d p) ((ticks T).prod volume) := by
  have h : Measurable (spread freeK d p) := (spread_meas free_meas d).comp measurable_prodMk_left
  refine (integrable_prod_iff h.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun t => (spread_space d p t).1,?_⟩
  simpa only [Real.norm_of_nonneg (spread_nn _ _ _),(spread_space d p _).2] using elapsed_mem hd p.1 T

theorem box_ticks (T : ℝ≥0) : box T univ = (ticks T).prod volume := by
  rw [box,timeSpace,← Measure.prod_restrict,Measure.restrict_univ]
  rfl

theorem spread_free (hd : 0 < d) (T : ℝ≥0) :
    Rows (box T univ) (rowLimit d T) (spread freeK d) := by
  refine ⟨spread_meas free_meas d,spread_nn d,?_,?_⟩
  · intro p
    rw [box_ticks]
    exact spread_prod hd T p
  intro p
  have hfin : IsFiniteMeasure (ticks T) := by
    constructor
    have h := congrArg (fun μ : Measure ℝ => μ univ) (ticks_map T)
    simp only [Measure.map_apply NNReal.continuous_coe.measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ] at h
    rw [h,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  rw [box_ticks,integral_prod _ (spread_prod hd T p)]
  simp only [(spread_space d p _).2]
  exact elapsed_bound hd p.1 T

theorem spread_killed (V : Theory10.Window) (hd : 0 < d) (T : ℝ≥0) :
    Rows (box T univ) (rowLimit d T) (spread (V.density Wiener) d) :=
  (spread_free hd T).of_le (spread_meas (V.density_meas Wiener) d) (spread_le V d)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.spread_le
#print axioms Unified.DotTakeover.L44.spread_free
#print axioms Unified.DotTakeover.L44.spread_killed
