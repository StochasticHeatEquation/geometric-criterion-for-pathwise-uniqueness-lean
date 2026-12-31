import L44.HeatRows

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

open Unified.Theory11.BandClosure (freeK free_meas)
variable {d : ℝ} {K : RowK}

theorem act_cut {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E B : Set α} {k : α → ST → ℝ} (f : α → ℝ) (hb : MeasurableSet B) (hm : MeasurableSet E)
    (hs : E ⊆ B) (z : ST) (h : ∀ x ∈ B, x ∉ E → k x z = 0) :
    act (μ.restrict B) k f z = act (μ.restrict E) k f z := by
  unfold act
  have eq := setIntegral_indicator (μ := μ) (s := B) (f := fun x => f x * k x z) hm
  rw [inter_eq_self_of_subset_right hs] at eq
  rw [← eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hb] with x hxB
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx]
  rw [h x hxB hx,mul_zero]

theorem spread_after (K : RowK) (d : ℝ) {x z : ST} (he : z.1 ≤ x.1) :
    spread K d x z = 0 := by
  simp [spread,elapsed,he.not_gt]

theorem box_cut (K : RowK) (d : ℝ) (b f : ST → ℝ) (hS : S ≤ T) {z : ST} (hz : z.1 ≤ S) :
    act (box T univ) (fun x y => b x * spread K d x y) f z =
      act (box S univ) (fun x y => b x * spread K d x y) f z := by
  refine act_cut f (measurableSet_Ioc.prod MeasurableSet.univ) (measurableSet_Ioc.prod MeasurableSet.univ)
    (fun _ h => ⟨⟨h.1.1,h.1.2.trans hS⟩,h.2⟩) z ?_
  intro x hx he
  have h : S ≤ x.1 := le_of_not_gt fun ht => he ⟨⟨hx.1.1,ht.le⟩,hx.2⟩
  rw [spread_after K d (hz.trans h),mul_zero]

def stamp (p : Point) : ST := (p.1,p.2.1)

theorem marks_cut (N : Measure Point) (U : Set ℝ) (δ M : ℝ)
    (K : RowK) (d : ℝ) (f : Point → ℝ) (hS : S ≤ T) {z : ST} (hz : z.1 ≤ S)
    (hu : MeasurableSet U) :
    act (N.restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)) (fun p => spread K d (stamp p)) f z =
      act (N.restrict (Ioo 0 S ×ˢ U ×ˢ Ioc δ M)) (fun p => spread K d (stamp p)) f z := by
  refine act_cut f (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc)) (measurableSet_Ioo.prod (hu.prod measurableSet_Ioc))
    (fun _ h => ⟨⟨h.1.1,h.1.2.le.trans hS⟩,h.2⟩) z ?_
  intro p hp he
  have h : S ≤ p.1 := le_of_not_gt fun ht => he ⟨⟨hp.1.1,ht⟩,hp.2⟩
  exact spread_after K d (hz.trans h)

include hu hb hc in
theorem deposit_mem (hd : 0 < δ) (M : ℝ) (hp : PredictableField F v) (hs : Square P T univ v) :
    ∀ᵐ ω ∂P, IntegrableOn (deposit c v ω) (Ioc 0 T ×ˢ U ×ˢ Ioc δ M) (D.N ω) := by
  have hm : Measurable (fun _ : ST => (1 : ℝ)) := measurable_const
  filter_upwards [markTest_mem D hu hb hc hd M hp hs hm (by simp)] with ω h
  apply Integrable.congr h
  filter_upwards with p
  simp only [markTest,mul_one]

include hu hb in
theorem marks_finite (T : ℝ≥0) (hd : 0 < δ) (M : ℝ) :
    ∀ᵐ ω ∂P, D.N ω (Ioc 0 T ×ˢ U ×ˢ Ioc δ M) < ∞ := by
  let W := markWindow a T hu hb hd M
  filter_upwards [D.version W] with ω h
  change D.N ω W.carrier < ∞
  rw [h]
  exact ENNReal.natCast_lt_top _

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.box_cut
#print axioms Unified.DotTakeover.L44.marks_cut
#print axioms Unified.DotTakeover.L44.deposit_mem
#print axioms Unified.DotTakeover.L44.marks_finite
