import L44.MarkColumns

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

omit m [IsProbabilityMeasure P] in
theorem force_general (K : RowK) (T : ℝ≥0) (ξ : Law Ω) (q : Emission Ω) :
    ForceRep K (Theory11.BandClosure.initial K ξ + duration K q) T ξ q := by
  intro ω
  filter_upwards [strip_ae (averaged_eq K T q ω),box_strict T,
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p he ht hp
  have ep : 0 < p.1 := hp.1.1
  unfold initialSource
  rw [Pi.add_apply,Pi.add_apply]
  congr 1
  · simp only [Theory11.BandClosure.initial,Theory11.BandClosure.spread,
      birth,act,realPoint,spread,elapsed,ite_eq_left ep,neg_zero,zero_mul,Real.exp_zero,
      lag,NNReal.coe_zero,sub_zero,one_mul]
  refine he.symm.trans ?_
  unfold averaged act
  apply integral_congr_ae
  filter_upwards with x
  rw [slab_spread K x ht]

omit m [IsProbabilityMeasure P] in
theorem force_killed (I : ℝ × ℝ) (T : ℝ≥0) (ξ : Law Ω) (q : Emission Ω) :
    ForceRep ((openInterval I).density Wiener)
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) T ξ q :=
  force_general _ _ _ _

omit m [IsProbabilityMeasure P] in
theorem force_free (T : ℝ≥0) (ξ : Law Ω) (q : Emission Ω) :
    ForceRep freeK (startFlow ξ + sourceFlow q) T ξ q := by
  have he : sourceFlow q = duration freeK q := by
    funext ω p
    apply integral_congr_ae
    filter_upwards with z
    simp only [freeK,lag]
    rw [← neg_sub p.2 z.2,heatKernel_neg]
  rw [he]
  exact force_general _ _ _ _

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.force_general
#print axioms Unified.DotTakeover.L44.force_killed
#print axioms Unified.DotTakeover.L44.force_free
