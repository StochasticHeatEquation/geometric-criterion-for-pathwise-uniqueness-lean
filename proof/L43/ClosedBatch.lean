import L43.FrontOrder

/-! For the closed mark prefix the same induction gives both the field
order and the terminal raw ordering, prior to inserting the whole batch. -/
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

variable [F.IsRightContinuous]

include hu hb hc in
theorem closed_batch (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (hp : PredictableField F u) (hv : PredictableField F v) (hs : Square P T univ v)
    (hx : Front D (V.density Wiener) T U δ M L c u ξ I)
    (hy : Front D freeK T U δ M L c v ξ I)
    (rx : PriorIdentity D (V.test Wiener) T U δ M L c u ξ I)
    (ry : PriorIdentity D heatTest T U δ M L c v ξ I) :
    stripOrder P T u v ∧
    ∀ S ≤ T, ∀ E ∈ ringSets, ∀ᵐ ω ∂P,
      PosLe (rawRead D S U δ M (V.test Wiener S (oneSet E)) c u
               (priorStart S (V.test Wiener S) ξ I (oneSet E)) ω)
        (rawRead D S U δ M (heatTest S (oneSet E)) c v
          (priorStart S (heatTest S) ξ I (oneSet E)) ω) := by
  have out := band_induction D hu hb hd hp hv
    (fun _ hS => front_step D hu hb hc hd hn hv hs hx hy hS)
  have ho : stripOrder P T u v := out.mono fun _ h => h.2
  refine ⟨ho,?_⟩
  intro S hS E hE
  have ord : ∀ᵐ ω ∂P, DepositOrder (D.N ω) (active S U δ M) c u v ω := by
    filter_upwards [out,D.atomic_support] with ω he ha
    exact samples_deposit hu hd hn hS ha he.1
  have ht : TestPair (V.test Wiener S (oneSet E)) (heatTest S (oneSet E)) := by
    apply window_tests V S (one_test (ring_meas hE)).1 (one_bound E)
    intro y
    by_cases h : y ∈ E <;> simp [oneSet,h]
  have htest := ht.with_damp (rate_pos a hd hc.nonneg).le S
  have h := prior_damped_le D hu hb hc hd hn hv hs (hy.mono fun _ h => h.1) hS htest ho ord ξ I
  filter_upwards [rx S hS E hE,ry S hS E hE,h] with ω hl hr hp'
  rw [hl,hr]
  exact hp'

variable [F.IsComplete P]

include hu hb hc in
theorem free_prior_of_killed (hξ : Measurable[F 0] ξ)
    (h : PriorComparison D V T U c ξ I) : FreePrior D T U c ξ I := by
  intro i k j e he
  have hm : (0:ℝ) < i+1 := by positivity
  obtain ⟨_,ha⟩ := killed_insert_unlocalize D hu hb hm hc (I.limit k) V hξ T
  obtain ⟨b,hb'⟩ := ha.2.1 _ (lower_pos j).le
  obtain ⟨ho,hr⟩ := h i k j b e hb' he
  exact ⟨ho.mono fun _ hw => hw.mono fun _ q => q.1.trans q.2,
    fun S hS E hE => (hr S hS E hE).mono fun _ q => q.1.trans q.2⟩

end Unified.Theory11.BandClosure
