import Unified.Theory10.StateTransfer
import Unified.Theory10.BoundClass
import Unified.MildStableRisk

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv

theorem marked_sum
    {Ω : Type*} (S : ℝ≥0) (U V : Set ℝ) (g h : Ω → ℝ≥0 × ℝ → ℝ) :
    markPart S U V (g + h) = markPart S U V g + markPart S U V h := by
  funext z
  by_cases hz : z.2 ∈ Ioc 0 S ×ˢ U ×ˢ V <;> simp [markPart,hz,mul_add]

/-- Superposition on the same noise and filtration. Construct the jump of
the sum from its own clock, then identify it in the countable basis. -/
theorem full_sum
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Heat) {T : ℝ≥0} {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ}
    {G G' Gsum : Ω → ℝ × ℝ → ℝ} (hc : Multiplier F U c L)
    (hx : Full D A T U c u G) (hy : Full D A T U c v G')
    (hg : ∀ S ≤ T, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, Gsum ω p = G ω p + G' ω p) :
    Full D A T U c (u + v) Gsum := by
  have hp : PredictableField F (u + v) := Measurable.add hx.1 hy.1
  have hf : Square P T univ (u + v) := by
    filter_upwards [hx.2.1,hy.2.1] with ω h1 h2 using h1.add h2
  refine ⟨hp,hf,?_⟩
  intro S hS
  obtain ⟨X,hX,ex⟩ := hx.2.2 S hS
  obtain ⟨Y,hY,ey⟩ := hy.2.2 S hS
  obtain ⟨J,hJ⟩ := jump_exists Conv.basis D (drive_pred A hc hp S)
    (show MeasurableSet (bandSet U (Ioi 0)) from measurable_snd (hu.prod measurableSet_Ioi))
    (jump_clock hu hb a (drive_supp A hc S (u + v)) (drive_mem hu A hc hp hf hS))
  have he (i : Conv.indices) : ∀ᵐ ω ∂P, ∀ t, ⟪Conv.basis i,J t ω⟫ =
      ⟪Conv.basis i,X t ω⟫ + ⟪Conv.basis i,Y t ω⟫ := by
    have h := read_jump D Conv.basis Subset.rfl hJ i
    have eq : coordTest Conv.basis (drive A S c (u + v)) i =
        coordTest Conv.basis (drive A S c u) i + coordTest Conv.basis (drive A S c v) i := by
      funext ω p
      by_cases ht : 0 < p.1 <;>
        simp [coordTest,vecTest,drive,ht,mul_add,add_smul,inner_add_right]
    rw [eq,marked_sum] at h
    exact h.unique ((read_jump D Conv.basis Subset.rfl hX i).add
      (read_jump D Conv.basis Subset.rfl hY i))
  refine ⟨J,hJ,?_⟩
  filter_upwards [ae_all_iff.mpr he,ex,ey,hg S hS] with ω hh h1 h2 h3
  have eq : J S ω = X S ω + Y S ω := by
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_add_right,hh i S]
  filter_upwards [h1,h2,h3,ae_mono (show Clock.spaceTime S ≤ (volume : Measure (ℝ × ℝ))
    by rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self)
    (Lp.coeFn_add (X S ω) (Y S ω))] with p hx' hy' hg' hp'
  change slice u ω p + slice v ω p = _
  rw [hx',hy',hg',eq,hp',Pi.add_apply]
  ring

def sum_state
    {Ω : Type*} (X Y : Ω → FiniteMeasure ℝ) (ω : Ω) : FiniteMeasure ℝ :=
  ⟨(X ω).toMeasure + (Y ω).toMeasure, inferInstance⟩

theorem sum_evaluate
    {Ω : Type*} (X Y : Ω → FiniteMeasure ℝ) (ω : Ω) {φ : ℝ → ℝ} {B : ℝ}
    (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ B) :
    evaluate (sum_state X Y) φ ω = evaluate X φ ω + evaluate Y φ ω := by
  have hi (μ : FiniteMeasure ℝ) : Integrable φ μ.toMeasure :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  exact integral_add_measure (hi (X ω)) (hi (Y ω))

/-- A statement for the whole finite measure. Each test can use its own
exceptional null set, including at a deterministic insertion time. -/
theorem full_formulas_sum
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ} {S : ℝ≥0}
    {c u v : ℝ≥0 → Ω → ℝ → ℝ} {X Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z Z' Zsum : (ℝ → ℝ) → Ω → ℝ}
    (hx : FullFormulas D S U c u X K Z) (hy : FullFormulas D S U c v Y K Z')
    (hz : ∀ φ, BTest φ → ∀ᵐ ω ∂P, Zsum φ ω = Z φ ω + Z' φ ω) :
    FullFormulas D S U c (u + v) (sum_state X Y) K Zsum := by
  intro φ hm B hb
  obtain ⟨J,hj,ej⟩ := hx φ hm B hb
  obtain ⟨L,hl,el⟩ := hy φ hm B hb
  refine ⟨J+L,?_,?_⟩
  · have eq : scalarRead (backward c (K φ)) (u + v) =
        scalarRead (backward c (K φ)) u + scalarRead (backward c (K φ)) v := by
      funext ω p
      simp only [scalarRead,backward,Pi.add_apply,mul_add,add_smul]
    rw [eq,marked_sum]
    exact hj.add hl
  filter_upwards [ej,el,hz φ ⟨hm,B,hb⟩] with ω h1 h2 h3
  rw [sum_evaluate X Y ω hm hb,h1,h2,h3,Pi.add_apply,Pi.add_apply]
  ring

/-- Agreement of the fields on a strip suffices for equality of all
state pairings. The argument uses every positive mark via a countable cover. -/
theorem full_formulas_unique
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ} (hu : MeasurableSet U)
    {S T : ℝ≥0} {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ}
    {X Y : Ω → FiniteMeasure ℝ} {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    {Z : (ℝ → ℝ) → Ω → ℝ}
    (hc : Multiplier F U c L) (hS : S ≤ T)
    (hk : ∀ φ, BTest φ → Measurable (K φ))
    (hp : PredictableField F u) (hq : PredictableField F v)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2)
    (hx : FullFormulas D S U c u X K Z) (hy : FullFormulas D S U c v Y K Z) :
    X =ᵐ[P] Y := by
  apply probe_agreement
  intro j
  let φ : ℝ → ℝ := Resolve.probe j
  have hφ : BTest φ := ⟨(Resolve.probe j).continuous.measurable,_,
    (Resolve.probe j).norm_coe_le_norm⟩
  obtain ⟨hm,B,hB⟩ := hφ
  have hf := hk φ ⟨hm,B,hB⟩
  obtain ⟨J,hj,ex⟩ := hx φ hm B hB
  obtain ⟨L',hl,ey⟩ := hy φ hm B hB
  have hsub : box S U ≤ box T univ := Measure.restrict_mono_set _
    (show Ioc 0 S ×ˢ U ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from
      fun _ h => ⟨⟨h.1.1,h.1.2.trans hS⟩,trivial⟩)
  have ha : ∀ᵐ ω ∂P, scalarRead (backward c (K φ)) u ω =ᵐ[box S U]
      scalarRead (backward c (K φ)) v ω := by
    filter_upwards [he] with ω hw
    filter_upwards [ae_mono hsub hw] with p h using congrArg (backward c (K φ) ω p) h
  have eq : markPart S U (Ioi 0) (scalarRead (backward c (K φ)) u) =ᵐ[P.prod (intensity a)]
      markPart S U (Ioi 0) (scalarRead (backward c (K φ)) v) := by
    filter_upwards [ae_all_iff.mpr fun i : ℕ =>
      lift_tests hu a (read_pred hc hp hf) (read_pred hc hq hf) ha (i:ℝ)] with p h
    by_cases e : p.2 ∈ Ioc 0 S ×ˢ U ×ˢ Ioi (0:ℝ)
    · obtain ⟨i,hi⟩ := exists_nat_gt p.2.2.2
      have e' : p.2 ∈ Ioc 0 S ×ˢ U ×ˢ Ioc (0:ℝ) (i:ℝ) :=
        ⟨e.1,e.2.1,e.2.2,hi.le⟩
      simpa only [markPart,indicator_of_mem e,indicator_of_mem e'] using h i
    simp only [markPart,indicator_of_notMem e]
  filter_upwards [ex,ey,(hj.congr_field hl.predictable eq).unique hl] with ω h1 h2 h3
  exact h1.trans ((congrArg (Z φ ω + ·) (h3 S)).trans h2.symm)

/-- Extend domain order to larger data using a nonnegative solution for
the excess. The larger solution can be any version on the same driver. -/
theorem order_by_excess
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Heat) {S T : ℝ≥0} {L : ℝ} {c w u v b : ℝ≥0 → Ω → ℝ → ℝ}
    {W X Y N : Ω → FiniteMeasure ℝ} {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    {G G' Gsum : Ω → ℝ × ℝ → ℝ} {Z Z' Zsum : (ℝ → ℝ) → Ω → ℝ}
    (hc : Multiplier F U c L) (hS : S ≤ T) (hk : ∀ φ, BTest φ → Measurable (K φ))
    (hw : Ordered P T W X w u) (hp : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ v p.1 ω p.2)
    (hx : Full D A T U c u G) (hy : Full D A T U c v G') (hn : Full D A T U c b Gsum)
    (hX : FullFormulas D S U c u X K Z) (hY : FullFormulas D S U c v Y K Z')
    (hN : FullFormulas D S U c b N K Zsum)
    (hg : ∀ r ≤ T, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime r, Gsum ω p = G ω p + G' ω p)
    (hz : ∀ φ, BTest φ → ∀ᵐ ω ∂P, Zsum φ ω = Z φ ω + Z' φ ω) :
    Ordered P T W N w b := by
  have hsum := full_sum D hu hb A hc hx hy hg
  have he := full_unique D hu hb A hc hsum hn
  have hm := full_formulas_unique D hu hc hS hk hsum.1 hn.1 he
    (full_formulas_sum D hX hY hz) hN
  filter_upwards [hw,hp,he,hm] with ω ho hp' he' hm'
  refine ⟨?_,?_⟩
  · rw [← hm']
    apply ho.1.trans
    change (X ω).toMeasure ≤ (X ω).toMeasure + (Y ω).toMeasure
    exact le_add_of_nonneg_right bot_le
  filter_upwards [ho.2,hp',he'] with p h1 h2 h3
  rw [← h3]
  exact ⟨h1.1,h1.2.trans (le_add_of_nonneg_right h2)⟩

end SHEUnified.R2
