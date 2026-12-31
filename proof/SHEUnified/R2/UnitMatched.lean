import Unified.Local20.SingleGap
import Unified.Local20.CapConcrete
import Unified.Theory10.InsertLocal

open MeasureTheory Set Filter
open scoped NNReal ENNReal Unified.Conv
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10

/-- Physical input for a finite family of insertions. At a common time
none of that batch is part of the predictable input. -/
def insert_data
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) : Conv.Space :=
  Local20.Cap.emitted (ξ ω) (fun _ => 0) (fun i => I.time i ω) (fun i => I.mass i ω)

theorem insert_data_repr
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) :
    (insert_data ξ I ω : Local20.Field) =ᵐ[Local20.slab]
      beforeInput I (startFlow ξ) impulseFlow ω := by
  have h := Local20.Cap.emitted_eq (ξ ω) (q := fun _ => 0) measurable_const
    (integrable_zero _ _ _) (fun i => I.time i ω) (fun i => I.mass i ω)
  filter_upwards [h] with p hp
  unfold insert_data
  rw [hp]
  simp only [Local20.Cap.beforeFlow,Local20.Cap.source,zero_mul,integral_zero,add_zero]
  rfl

/-- The first altered mass can be at the stop itself. Strict predecessors
are unchanged, which is enough for equality on the closed prefix. -/
theorem insert_discount_prefix
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} (P : Measure Ω)
    {n : ℕ} (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (k η : ℝ≥0) :
    Local20.Single.Prefix P (I.hit k)
      (Local20.Single.base η (insert_data ξ (I.limit k)))
      (Local20.Single.base η (insert_data ξ I)) := by
  refine ae_of_all _ fun ω => ?_
  filter_upwards [Local20.Single.discount_ae η (insert_data ξ (I.limit k) ω),
    Local20.Single.discount_ae η (insert_data ξ I ω),
    insert_data_repr ξ (I.limit k) ω,insert_data_repr ξ I ω] with p hx hy hx' hy'
  intro hp
  simp only [Local20.Single.base,hx,hy]
  change Local20.Single.w η p * insert_data ξ (I.limit k) ω p =
    Local20.Single.w η p * insert_data ξ I ω p
  rw [hx',hy',I.input_eq (startFlow ξ) impulseFlow p hp.2]

/-- The ordinary finite-band equations imply all three fields of Matched.
The samplewise square norms require no moment bound in probability. -/
theorem unit_insert_matched
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Unified.Stable.Index} {M L : ℝ} {κ ι : Type*} [Countable ι] [Countable κ]
    (e : HilbertBasis ι ℝ Local20.Hilbert) (d : HilbertBasis κ ℝ Conv.Space)
    (D : Unified.Stable.MarkedPRM a P F) {c : ℝ≥0 → Ω → ℝ → ℝ}
    {U : Set ℝ} (hb : Bornology.IsBounded U) (hc : Multiplier F U c L)
    (hn : ∀ s ω y, 0 ≤ c s ω y) (hm : 0 < M)
    {ε : ℕ → ℝ} (he : ∀ j, 0 ≤ ε j)
    {n : ℕ} (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {b : ℕ → ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (h : ∀ j, ∃ J, Local20.Single.Solution d D M (Ioc (ε j) M) c (insert_data ξ I) (H j) J)
    (hl : ∀ k j : ℕ, ∃ J, Local20.Single.Solution d D M (Ioc (ε j) M) c
      (insert_data ξ (I.limit k)) (b k j) J) {S : ℝ≥0} (hS : S ≤ 1) :
    Matched P F S I H b := by
  obtain ⟨R,hR,hr⟩ := Local20.Cap.support P hb hc.supp
  obtain ⟨δ,_,hd,η,hη⟩ := Local20.Single.choose_discount a hm L R
  have hcoeff := Local20.Cap.coefficient P hc.pred
    (B := L) (fun s ω y => ⟨hn s ω y,(le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hc.bound s ω y)⟩)
  refine ⟨fun k j => (hl k j).choose_spec.pred,?_,?_⟩
  · intro k j
    have hsq : Square P 1 univ (b k j) :=
      Local20.Single.square_box (hl k j).choose_spec.mem
    exact hsq.mono fun _ hw => hw.mono_measure (box_mono hS univ)
  intro k j
  have r : Local20.Single.Params P F a M L R c (Ioc (ε j) M) η δ :=
    ⟨hm,hc.nonneg,hR,hcoeff,hr,hc.pred,measurableSet_Ioc,
      fun _ hp => ⟨(he j).trans_lt hp.1,hp.2⟩,hη,hd⟩
  have hsame := Local20.Single.before_unique e r (I.stop_hit k)
    (hl k j).choose_spec (h j).choose_spec (insert_discount_prefix P ξ I k η)
  filter_upwards [hsame] with ω hω
  rw [Local20.Cap.unit_slab,← Local20.Cap.map_box,Local20.Cap.embedding.ae_map_iff] at hω
  filter_upwards [(Measure.absolutelyContinuous_of_le (box_mono hS univ)).ae_le hω,
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp ht
  intro hhit
  have hbefore : Local20.Cap.Before (I.hit k ω) (Local20.Cap.embed p) := by
    simpa only [Local20.Cap.Before, Local20.Cap.embed, Prod.map, Real.toNNReal_coe] using
      And.intro ht.1.1 hhit
  simpa [Local20.Cap.view,Couple.Lip.slice,Local20.Cap.embed] using hp hbefore

end SHEUnified.R2
