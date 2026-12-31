import L44.Prefix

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

open Unified.Theory11.BandClosure (freeK)
variable {d : ℝ}

def birth (K : RowK) (d : ℝ) (η : FiniteMeasure ℝ) :=
  act η.toMeasure (fun x => spread K d (0,x)) (fun _ => 1)

def initialSource (K : RowK) (d : ℝ) (T : ℝ≥0) (ξ : Law Ω) (q : Emission Ω) (ω : Ω)
    (z : ST) : ℝ :=
  birth K d (ξ ω) z + act (box T univ) (spread K d) (fun x => q (ω,x)) z

def impulses (N : Measure Point) (K : RowK) (d : ℝ) (T : ℝ≥0) (U : Set ℝ)
    (δ M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :=
  act (N.restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)) (fun p => spread K d (stamp p)) (deposit c u ω)

def origins (N : Measure Point) (K : RowK) (d : ℝ) (T : ℝ≥0) (U : Set ℝ)
    (δ M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Law Ω) (q : Emission Ω) (ω : Ω) (z : ST) :=
  initialSource K d T ξ q ω z + impulses N K d T U δ M c u ω z

theorem birth_le (V : Theory10.Window) (hd : 0 < d) (T : ℝ≥0)
    {η ρ : FiniteMeasure ℝ} (h : η.toMeasure ≤ ρ.toMeasure) :
    ∀ᵐ z ∂box T univ, PosLe (birth (V.density Wiener) d η z) (birth freeK d ρ z) := by
  have hm : Measurable (fun x : ℝ => ((0:ℝ≥0),x)) := measurable_const.prodMk measurable_id
  have hp := (spread_free hd T).pull hm
  have hc : Integrable (fun _ : ℝ => (1:ℝ)) η.toMeasure := integrable_const _
  have hr : Integrable (fun _ : ℝ => (1:ℝ)) ρ.toMeasure := integrable_const _
  have ho := hp.apply_le (fun x y => spread_le V d (0,x) y) hc
    (f := fun _ => 1) (ae_of_all _ fun _ => ⟨zero_le_one,le_rfl⟩)
  filter_upwards [ho,(hp.prod hr).prod_left_ae] with z hz hi
  exact ⟨hz.1,hz.2.trans (integral_mono_measure h
    (ae_of_all _ fun x => mul_nonneg zero_le_one (spread_nn d (0,x) z)) hi)⟩

omit [IsProbabilityMeasure P] in
theorem initialSource_le (V : Theory10.Window) (hd : 0 < d) (data : PairData F P I T ξ ν q r) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, PosLe (initialSource (V.density Wiener) d T ξ q ω z)
      (initialSource freeK d T ν r ω z) := by
  filter_upwards [data.start,data.source,data.right.mass] with ω hx hq hi
  have h := (spread_free hd T).apply_le (spread_le V d) hi (f := fun x => q (ω,x))
    (hq.mono fun _ h => ⟨h.1,h.2.1⟩)
  filter_upwards [birth_le V hd T hx,h] with z hz ho
  exact hz.plus ho

include hu in
omit [IsProbabilityMeasure P] m in
theorem impulses_le (V : Theory10.Window) (hd : 0 < d) (hS : S ≤ T)
    {N : Measure Point} (hfin : N (Ioc 0 T ×ˢ U ×ˢ Ioc δ M) < ∞)
    {ω : Ω} (hi : IntegrableOn (deposit c v ω) (Ioc 0 T ×ˢ U ×ˢ Ioc δ M) N)
    (h : DepositOrder N (Ioo 0 S ×ˢ U ×ˢ Ioc δ M) c u v ω) :
    ∀ᵐ z ∂box S univ, PosLe (impulses N (V.density Wiener) d T U δ M c u ω z)
      (impulses N freeK d T U δ M c v ω z) := by
  let A := Ioo 0 S ×ˢ U ×ˢ Ioc δ M
  have ha : A ⊆ Ioc 0 T ×ˢ U ×ˢ Ioc δ M :=
    fun _ h => ⟨⟨h.1.1,h.1.2.le.trans hS⟩,h.2⟩
  have hf : IsFiniteMeasure (N.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono ha).trans_lt hfin⟩
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  have ho := ((spread_free hd S).pull hm).apply_le
    (fun x => spread_le V d (stamp x)) (hi.mono_set ha) (f := deposit c u ω) h
  filter_upwards [ho,box_strict S] with z hz hlt
  unfold impulses
  rw [marks_cut N U δ M _ _ _ hS hlt.le hu,marks_cut N U δ M _ _ _ hS hlt.le hu]
  exact hz

include hu hb hc in
theorem origins_le (V : Theory10.Window) (hd : 0 < d) (hδ : 0 < δ) (M : ℝ)
    (data : PairData F P I T ξ ν q r) (hp : PredictableField F v) (hs : Square P T univ v) :
    ∀ᵐ ω ∂P, ∀ S ≤ T, DepositOrder (D.N ω) (Ioo 0 S ×ˢ U ×ˢ Ioc δ M) c u v ω →
      ∀ᵐ z ∂box S univ, PosLe (origins (D.N ω) (V.density Wiener) d T U δ M c u ξ q ω z)
        (origins (D.N ω) freeK d T U δ M c v ν r ω z) := by
  filter_upwards [initialSource_le V hd data,marks_finite D hu hb T hδ M,
    deposit_mem D hu hb hc hδ M hp hs] with ω h hf hi S hS ho
  filter_upwards [ae_mono (box_mono hS _) h,impulses_le hu V hd hS hf hi ho] with z h₁ h₂
  exact h₁.plus h₂

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.birth_le
#print axioms Unified.DotTakeover.L44.initialSource_le
#print axioms Unified.DotTakeover.L44.impulses_le
#print axioms Unified.DotTakeover.L44.origins_le
