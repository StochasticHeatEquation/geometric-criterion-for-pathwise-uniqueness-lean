import L44.RawRows

/-! Deterministic signed input. The underlying point measure below
will be the actual PRM restricted to the full finite time-mark window. -/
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

def birthTotal (η : FiniteMeasure ℝ) (T : ℝ≥0) (μ : Measure Point) (f : Point → ℝ)
    (g : Test) (K : RowK) (d : ℝ) (z : ST) :=
  birth K d η z + act (box T univ) (spread K d) g z +
    act μ (fun p => spread K d (stamp p)) f z

def testTotal (η : FiniteMeasure ℝ) (T : ℝ≥0) (μ : Measure Point) (f : Point → ℝ)
    (g φ : Test) :=
  (∫ x, φ (0,x) ∂η.toMeasure) + (∫ x, g x * φ x ∂box T univ) + ∫ p, f p * φ (stamp p) ∂μ

def beforeTest (S : ℝ≥0) (φ : Test) := ∀ z : ST, S < z.1 → φ z = 0

theorem before_free (S : ℝ≥0) (f : ℝ → ℝ) : beforeTest S (heatTest S f) := by
  intro z h
  rw [heatTest,ite_eq_right h.ne',backwardTest_zero h.le]

theorem before_killed (V : Theory10.Window) (S : ℝ≥0) (f : ℝ → ℝ) :
    beforeTest S (V.test Wiener S f) := by
  intro z h
  rw [Theory10.Window.test,ite_eq_right h.ne',ite_eq_right h.not_gt]

theorem beforeTest.damp {f : Test} (h : beforeTest S f) (d : ℝ) :
    beforeTest S (damped d S f) := fun z e => by rw [damped,h z e,mul_zero]

theorem cut_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E B : Set α} {f : α → ℝ} (hb : MeasurableSet B) (he : MeasurableSet E)
    (hs : E ⊆ B) (h : ∀ x ∈ B, x ∉ E → f x = 0) :
    (∫ x in B, f x ∂μ) = ∫ x in E, f x ∂μ := by
  have eq := setIntegral_indicator (μ := μ) (s := B) (f := f) he
  rw [inter_eq_self_of_subset_right hs] at eq
  rw [← eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hb] with x hx
  by_cases h' : x ∈ E
  · rw [indicator_of_mem h']
  rw [indicator_of_notMem h',h x hx h']

theorem cut_box {f : Test} (g : Test) (hS : S ≤ T) (h : beforeTest S f) :
    (∫ x, g x * f x ∂box T univ) = ∫ x, g x * f x ∂box S univ := by
  refine cut_integral (measurableSet_Ioc.prod MeasurableSet.univ)
    (measurableSet_Ioc.prod MeasurableSet.univ)
    (fun _ h => ⟨⟨h.1.1,h.1.2.trans hS⟩,h.2⟩) ?_
  intro x hx e
  have ht : S < x.1 := lt_of_not_ge fun hh => e ⟨⟨hx.1.1,hh⟩,hx.2⟩
  rw [h x ht,mul_zero]

include hu in
omit m [IsProbabilityMeasure P] in
theorem cut_total {f : Test} (hS : S ≤ T) (h : beforeTest S f) (N : Measure Point)
    (δ M : ℝ) (ξ : Law Ω) (q : Emission Ω) (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    testTotal (ξ ω) T (N.restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)) (deposit c u ω)
      (fun p => q (ω,p)) f =
      funded ξ q S f ω + markRead N S U δ M c u ω f := by
  unfold testTotal
  rw [cut_box (fun p => q (ω,p)) hS h]
  unfold funded startRead massRead sourceRead markRead
  rw [Pi.add_apply]
  congr 1
  refine cut_integral (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))
    (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))
    (fun _ h => ⟨⟨h.1.1,h.1.2.trans hS⟩,h.2⟩) ?_
  intro x hx e
  have ht : S < x.1 := lt_of_not_ge fun hh => e ⟨⟨hx.1.1,hh⟩,hx.2⟩
  rw [h (stamp x) ht,mul_zero]

include hu hc in
omit [IsProbabilityMeasure P] in
theorem charge_read (a : Index) (δ : ℝ) {f : Test} (hS : S ≤ T) (h : beforeTest S f)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    (∫ x, charge a δ c u ω x * f x ∂box T univ) = tailRead a S U δ c u f ω := by
  rw [cut_box _ hS h]
  have e : (∫ x, charge a δ c u ω x * f x ∂box S univ) =
      ∫ x, charge a δ c u ω x * f x ∂box S U := by
    refine cut_integral (measurableSet_Ioc.prod MeasurableSet.univ)
      (measurableSet_Ioc.prod hu) (Set.prod_mono Subset.rfl (subset_univ U)) ?_
    intro p hp hn
    have hx : p.2 ∉ U := fun h => hn ⟨hp.1,h⟩
    simp [charge,hc.supp _ _ _ hx]
  rw [e,tailRead,tailDrift,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [charge,cost,vecTest,weighted,scalarRead,backward,smul_eq_mul,mul_assoc]

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.cut_total
#print axioms Unified.DotTakeover.L44.charge_read
