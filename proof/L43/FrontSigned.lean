import L43.PriorScalar
import L44.R4Entry

/-! The deterministic signed-input identity for zero density is enough
for the finite table. No further identity for random insertions is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable {n : ℕ} {I : Inserts F n} {ξ : Ω → FiniteMeasure ℝ}
    {K : RowK} {d : ℝ} {B : TestFamily} {V : Theory10.Window}
open Unified.Theory10.Window (slab lag)
variable {A : Heat}

include hu hb hc in
theorem front_of_signed (hd : 0 < δ) (hp : PredictableField F u) (hs : Square P T univ u)
    (hk : ∃ θ, Rows (box T univ) θ (Unified.DotTakeover.L44.spread K 0))
    (hr : ∀ d : ℝ, 0 < d → ∃ θ, Rows (box T univ) θ (Unified.DotTakeover.L44.spread K d))
    (ht : ∀ S φ, beforeTest S (B S φ)) (hφ : RingBound B)
    (h : SignedIdentity K B T) (he : RawTable D K T U δ M c u ξ I) :
    Front D K T U δ M L c u ξ I ∧ PriorIdentity D B T U δ M L c u ξ I := by
  let d := rate a δ L
  have hd' : 0 < d := rate_pos a hd hc.nonneg
  have hi := table_l1 D hu hb hc hd hp hs hk he
  obtain ⟨_,h0⟩ := hk
  obtain ⟨_,hdamp⟩ := hr d hd'
  have hpath : ∀ᵐ ω ∂P,
      (∀ᵐ z ∂box T univ, vecTest u ω z =
        (tableInput K d T ξ I ω z + impulses (D.N ω) K d T U δ M c u ω z) +
        act (box T univ) (fun x y => rebate a δ L c ω x *
          Unified.DotTakeover.L44.spread K d x y) (vecTest u ω) z) ∧
      ∀ S ≤ T, ∀ E ∈ ringSets,
        let φ := B S (oneSet E)
        rawRead D S U δ M φ c u (priorInput S ξ I φ) ω =
          priorDamped D S U δ M L c u ξ I (damped d S φ) ω := by
    filter_upwards [he,hi,charge_mem hu hb hc a δ hp hs,marks_finite D hu hb T hd M,
      deposit_mem D hu hb hc hd M hp hs] with ω hw hi' hj hf hv
    let N := (D.N ω).restrict (active T U δ M)
    have hN : IsFiniteMeasure N := ⟨by unfold N; rw [Measure.restrict_apply_univ]; exact hf⟩
    have ha : ∀ᵐ p ∂N, p.2.2 ≠ 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))] with p hh
      exact (hd.trans hh.2.2.1).ne'
    have hm := deposit_meas hc hp ω
    have he0 := combined_birth (N := N) h0 hm hv ha ξ I ω
    have hed := combined_birth (N := N) hdamp hm hv ha ξ I ω
    obtain ⟨hfield,hread⟩ := h d hd' (ξ ω) _ (combined_finite (N := N) (extras T I ω))
      _ (charge a δ c u ω) (vecTest u ω) (tagged_mem _ hm hv ha) (integrable_zero _ _ _) hj hi'
      (by
        filter_upwards [hw,he0] with z hz heq
        rw [heq]
        exact hz)
    constructor
    · filter_upwards [hfield,hed] with z hz heq
      rw [heq] at hz
      refine hz.trans (congrArg (tableInput K d T ξ I ω z +
        impulses (D.N ω) K d T U δ M c u ω z + ·) ?_)
      apply integral_congr_ae
      filter_upwards with x
      exact change_charge a δ L c u ω d z x K
    intro S hS E hE
    exact prior_scalar D hu hc hd hS (ht S _) (hφ S E hE).1 (hφ S E hE).2
      ξ I ω hm hv (hread S hS E hE)
  exact ⟨(hi.and hpath).mono fun _ e => ⟨e.1,e.2.1⟩,
    fun S hS E hE => hpath.mono fun _ e => e.2 S hS E hE⟩

end Unified.Theory11.BandClosure
