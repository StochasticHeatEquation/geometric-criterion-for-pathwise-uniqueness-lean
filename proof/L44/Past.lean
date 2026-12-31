import L44.Layers
import L43.Locality

/-! Attach the actual L43 stopped uniqueness proof to both domains.
Only the clipped input and the original field are compared here. -/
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
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

variable [F.IsComplete P] [F.IsRightContinuous]

def Prefix (P : Measure Ω) (T : ℝ≥0) (σ : Ω → ℝ≥0)
    (u v : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, (p.1 : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
    u p.1 ω p.2 = v p.1 ω p.2

include hu hb hc in
theorem band_prefix (data : PairData F P I T ξ ν q r) (k : ℕ) (hd : 0 < δ) (hm : δ < M)
    {x y : ℝ≥0 → Ω → ℝ → ℝ}
    (hx : Band D (stableHeat (some I)) T U δ M c x
      ((openInterval I).initial Wiener (trim (safe ξ ν k) ξ) +
        (openInterval I).source Wiener (clip (common T ξ ν r k) q)))
    (hy : Band D freeHeat T U δ M c y
      (startFlow (trim (safe ξ ν k) ν) + sourceFlow (clip (common T ξ ν r k) r)))
    (hu' : Band D (stableHeat (some I)) T U δ M c u
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q))
    (hv : Band D freeHeat T U δ M c v (startFlow ν + sourceFlow r)) :
    Prefix P T (common T ξ ν r k) x u ∧ Prefix P T (common T ξ ν r k) y v := by
  have hσ := common_stop data k
  constructor
  · refine Theory11.BandClosure.stopped_locality D hu hb (hd.trans hm)
      (stableHeat (some I)) hc hd.le hσ hx.1 hu'.1 hx.2.1 hu'.2.1 hx.2.2 hu'.2.2 ?_
    exact ae_of_all _ fun ω => (input_equal I T T ξ ν r k ξ q).mono fun _ h e =>
      (h ω (WithTop.coe_le_coe.mp e)).1
  refine Theory11.BandClosure.stopped_locality D hu hb (hd.trans hm)
    freeHeat hc hd.le hσ hy.1 hv.1 hy.2.1 hv.2.1 hy.2.2 hv.2.2 ?_
  exact ae_of_all _ fun ω => (input_equal I T T ξ ν r k ν r).mono fun _ h e =>
    (h ω (WithTop.coe_le_coe.mp e)).2

include hu hb hc in
theorem layer_read {A : Heat} {G G' : Ω → ℝ × ℝ → ℝ}
    (data : PairData F P I T ξ ν q r) (k : ℕ) (hd : 0 < δ) (hm : δ < M) (hS : S ≤ T)
    (hu' : Band D A T U δ M c u G) (hv : Band D A T U δ M c v G')
    (he : Prefix P T (common T ξ ν r k) u v)
    {f : ℝ≥0 × ℝ → ℝ} (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ 1)
    (z : Law Ω) (s : Emission Ω) :
    ∀ᵐ ω ∂P, ω ∈ safe ξ ν k → common T ξ ν r k ω = T →
      rawRead D S U δ M f c u
        (startRead (trim (safe ξ ν k) z) f + sourceRead S f (clip (common T ξ ν r k) s)) ω =
      rawRead D S U δ M f c v (startRead z f + sourceRead S f s) ω := by
  have hh : ∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ,
      (p.1 : WithTop ℝ≥0) ≤ (common T ξ ν r k ω : WithTop ℝ≥0) →
        u p.1 ω p.2 = v p.1 ω p.2 := he.mono fun _ h => ae_mono (box_mono hS univ) h
  have hr := raw_until D hu hb hc hd hm.le hu'.1 hv.1
    (hu'.2.1.mono fun _ h => h.mono_measure (box_mono hS _))
    (hv.2.1.mono fun _ h => h.mono_measure (box_mono hS _))
    (common_stop data k) hh hf hB (startRead z f + sourceRead S f s)
  filter_upwards [hr] with ω h e ht
  have hle : S ≤ common T ξ ν r k ω := hS.trans ht.ge
  refine Eq.trans ?_ (h (WithTop.coe_le_coe.mpr hle))
  have hz : trim (safe ξ ν k) z ω = z ω := indicator_of_mem e _
  simp only [rawRead,Pi.add_apply,startRead,hz,clip_read hle f s]

/-- Finite comparison only needs to produce one pair of solutions for
bounded initial masses and bounded time-space costs. Locality identifies
the pair with *any* given solutions up to the common stopping time. -/
def BoundedBands (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ (ξ ν : Law Ω) (q r : Emission Ω), PairData F P I T ξ ν q r →
    ∀ k : ℕ, Limited P T k ξ q → Limited P T k ν r →
    ∀ M δ : ℝ, 0 < δ → δ < M → ∃ x y,
      Band D (stableHeat (some I)) T U δ M c x
        ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) ∧
      Band D freeHeat T U δ M c y (startFlow ν + sourceFlow r) ∧
      stripOrder P T x y ∧ TestOrder D I T U δ M c x y ξ ν q r

def OrderedLayers (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ ν : Law Ω) (q r : Emission Ω) : Prop :=
  ∀ k : ℕ, ∀ M δ : ℝ, 0 < δ → δ < M →
    let E := safe ξ ν k
    let σ := common T ξ ν r k
    ∃ x y, Band D (stableHeat (some I)) T U δ M c x
        ((openInterval I).initial Wiener (trim E ξ) + (openInterval I).source Wiener (clip σ q)) ∧
      Band D freeHeat T U δ M c y (startFlow (trim E ν) + sourceFlow (clip σ r)) ∧
      stripOrder P T x y ∧
        TestOrder D I T U δ M c x y (trim E ξ) (trim E ν) (clip σ q) (clip σ r)

include hu hb hc in
theorem order_from_layers (data : PairData F P I T ξ ν q r)
    (hsmall : OrderedLayers D I T U c ξ ν q r) : FiniteOrder D I T U c ξ ν q r := by
  intro M δ hd hm u v hu' hv
  choose x y hx hy hfield hread using fun k : ℕ => hsmall k M δ hd hm
  have h (k : ℕ) := band_prefix D hu hb hc data k hd hm (hx k) (hy k) hu' hv
  constructor
  · filter_upwards [exhaust data,ae_all_iff.mpr hfield,ae_all_iff.mpr (fun k => (h k).1),
      ae_all_iff.mpr (fun k => (h k).2)] with ω hω ho hl hr
    obtain ⟨k,_,ht⟩ := hω.exists
    filter_upwards [ho k,hl k,hr k,ae_restrict_mem
      (measurableSet_Ioc.prod MeasurableSet.univ)] with p e e1 e2 hp
    have hle := WithTop.coe_le_coe.mpr (hp.1.2.trans ht.ge)
    rw [← e1 hle,← e2 hle]
    exact e
  intro S hS E hE
  let V := openInterval I
  have hl (k : ℕ) := layer_read D hu hb hc data k hd hm hS (hx k) hu' (h k).1
    (V.test_meas Wiener S (one_test (ring_meas hE)).1)
    (V.test_bound Wiener S (one_bound E)) ξ q
  have hr (k : ℕ) := layer_read D hu hb hc data k hd hm hS (hy k) hv (h k).2
    (heatTest_meas S (one_test (ring_meas hE)).1)
    (heatTest_bound S (one_test (ring_meas hE)).1 (one_bound E)) ν r
  filter_upwards [exhaust data,ae_all_iff.mpr hl,ae_all_iff.mpr hr,
    ae_all_iff.mpr (fun k => hread k S hS E hE)] with ω hω h1 h2 h3
  obtain ⟨k,he,ht⟩ := hω.exists
  have ho := h3 k
  dsimp only at ho ⊢
  rw [h1 k he ht,h2 k he ht] at ho
  exact ho

include hu hb hc in
theorem finite_order_of_layers (data : PairData F P I T ξ ν q r)
    (hsmall : BoundedBands D I T U c) : FiniteOrder D I T U c ξ ν q r :=
  order_from_layers D hu hb hc data fun k =>
    hsmall _ _ _ _ (layer_data data k) k (bounded_pair data k).1 (bounded_pair data k).2

end Unified.DotTakeover.L44
