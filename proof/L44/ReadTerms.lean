import L44.ReadBounds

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

variable {f g : Test}

def PosLe (x y : ℝ) := 0 ≤ x ∧ x ≤ y

theorem PosLe.plus {a b d e : ℝ} (h : PosLe a b) (k : PosLe d e) :
    PosLe (a + d) (b + e) := ⟨add_nonneg h.1 k.1,add_le_add h.2 k.2⟩

theorem PosLe.times {a b d e : ℝ} (h : PosLe a b) (k : PosLe d e) :
    PosLe (a * d) (b * e) :=
  ⟨mul_nonneg h.1 k.1,mul_le_mul h.2 k.2 k.1 (h.1.trans h.2)⟩

theorem PosLe.integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (h : ∀ᵐ x ∂μ, PosLe (f x) (g x)) (hi : Integrable g μ) :
    PosLe (∫ x, f x ∂μ) (∫ x, g x ∂μ) :=
  ⟨integral_nonneg_of_ae (h.mono fun _ e => e.1),
    integral_mono_of_nonneg (h.mono fun _ e => e.1) hi (h.mono fun _ e => e.2)⟩

omit [IsProbabilityMeasure P] in
theorem inputs_le (data : PairData F P I T ξ ν q r) (hS : S ≤ T) (h : TestPair f g) :
    ∀ᵐ ω ∂P, PosLe ((startRead ξ f + sourceRead S f q) ω)
      ((startRead ν g + sourceRead S g r) ω) := by
  filter_upwards [data.start,data.source,source_mem hS data.right h.gm h.gb] with ω hs hq hr
  refine PosLe.plus ?_ ?_
  · have h0 := PosLe.integral (ae_of_all (ξ ω).toMeasure fun y =>
      show PosLe (f (0,y)) (g (0,y)) from h.le _) (massRead_mem h.gm h.gb _ _)
    exact ⟨h0.1,h0.2.trans (integral_mono_measure hs
      (ae_of_all _ fun y => (h.le (0,y)).1.trans (h.le (0,y)).2)
      (massRead_mem h.gm h.gb 0 (ν ω)))⟩
  apply PosLe.integral _ hr
  filter_upwards [ae_mono (box_mono hS univ) hq] with p hp
  exact PosLe.times ⟨hp.1,hp.2.1⟩ (h.le p)

def markTest (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (f : Test) (p : Point) : ℝ :=
  deposit c u ω p * f (p.1,p.2.1)

def markRead (N : Measure Point) (S : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (f : Test) : ℝ :=
  ∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, markTest c u ω f p ∂N

include hu hb hc in
theorem markTest_mem (hd : 0 < δ) (M : ℝ) (hp : PredictableField F u)
    (hs : Square P S univ u) (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ 1) :
    ∀ᵐ ω ∂P, IntegrableOn (markTest c u ω f) (Ioc 0 S ×ˢ U ×ˢ Ioc δ M) (D.N ω) := by
  have hi := band_one (c := c) (u := u) (f := f) hu hb hd M (backward_sq hc hp hs hf hB) a
  have hv : MarkedPredictable F (bandNoise S U δ M c u f) :=
    part_pred hu measurableSet_Ioc (read_pred hc hp hf)
  filter_upwards [D.integrable_N hv hi S] with ω hω
  have h := hω.mono_set (show Ioc 0 S ×ˢ U ×ˢ Ioc δ M ⊆ {p : Point | p.1 ≤ S} from
    fun _ hp => hp.1.2)
  apply Integrable.congr h
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))] with p hp
  simp only [bandNoise,markPart,indicator_of_mem hp,weighted,scalarRead,backward,smul_eq_mul,
    markTest,deposit]
  ring

include hu hb hc in
theorem marks_le (hd : 0 < δ) (hp : PredictableField F v) (hs : Square P S univ v)
    (h : TestPair f g)
    (hm : ∀ᵐ ω ∂P, DepositOrder (D.N ω) (Ioc 0 S ×ˢ U ×ˢ Ioc δ M) c u v ω) :
    ∀ᵐ ω ∂P, PosLe (markRead (D.N ω) S U δ M c u ω f)
      (markRead (D.N ω) S U δ M c v ω g) := by
  filter_upwards [hm,markTest_mem D hu hb hc hd M hp hs h.gm h.gb] with ω ho hi
  apply PosLe.integral _ hi
  filter_upwards [ho] with p hp
  exact PosLe.times hp (h.le (p.1,p.2.1))

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.inputs_le
#print axioms Unified.DotTakeover.L44.markTest_mem
#print axioms Unified.DotTakeover.L44.marks_le
