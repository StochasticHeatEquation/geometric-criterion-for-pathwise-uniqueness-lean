import Unified.Theory10.BandRaw

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}
variable {H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {Z' : (ℝ → ℝ) → Ω → ℝ}
namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

/-- Order of finite-band endpoint readings. Only the countable algebra
is tested. Different tests and cutoffs may have different null sets. -/
def RawOrder (S : ℝ≥0) (U : Set ℝ) (ε : ℕ → ℝ) (M : ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (Z Z' : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ s ∈ ringSets, ∀ n, ε n ≤ M → ∀ᵐ ω ∂P,
    0 ≤ rawRead D S U (ε n) M (V.test W S (oneSet s)) c (H n) (Z (oneSet s)) ω ∧
    rawRead D S U (ε n) M (V.test W S (oneSet s)) c (H n) (Z (oneSet s)) ω ≤
      rawRead D S U (ε n) M (heatTest S (oneSet s)) c (H' n) (Z' (oneSet s)) ω

include hu hm hc in
theorem endpoint_exists (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) (z : Ω → ℝ) :
    ∃ J R, PairAt D U S M f c u z J R := by
  have hs : Square P S univ u := hh.finite.mono fun _ h => h.mono_measure (box_mono hS _)
  have hp := read_pred hc hh.target hf
  have hi := (small_local hu hm hp (backward_sq hc hh.target hs hf hB) a).some
  obtain ⟨J,hJ,_⟩ := (D.exists_compensated_iff (part_pred hu measurableSet_Ioc hp)).mpr
    hi.cost_finite
  exact ⟨J,fun ω => z ω + J S ω - tailRead a S U M c u f ω,hJ,ae_of_all _ fun _ => rfl⟩

include hu hb hm hc in
theorem endpoint_limits (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hk : FieldLimit F P T H' v) (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hν : CapState D S U M c v (heatTest S) Z' ν)
    (hφ : BTest φ) (z : Ω → ℝ) :
    ∃ J R, PairAt D U S M (V.test W S φ) c u z J R ∧
      TendstoInMeasure P (fun n => rawRead D S U (ε n) M (V.test W S φ) c (H n) z)
        atTop R ∧
      TendstoInMeasure P (fun n => rawRead D S U (ε n) M (heatTest S φ) c (H' n) (Z' φ))
        atTop (evaluate ν φ) := by
  obtain ⟨I,hi⟩ := hν _ hφ
  obtain ⟨hf,B,hB⟩ := hφ
  have hv := V.test_meas W S hf
  have hb' := V.test_bound W S hB
  obtain ⟨J,R,hj⟩ := endpoint_exists D hu hm hc hS hh hv hb' z
  exact ⟨J,R,hj,raw_limit D hu hb hm hc hS hh hv hb' hε he hj,
    raw_limit D hu hb hm hc hS hk (heatTest_meas S hf) (heatTest_bound S hf hB) hε he hi⟩

include hu hb hm hc in
theorem ring_from_fields (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hk : FieldLimit F P T H' v) (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hν : CapState D S U M c v (heatTest S) Z' ν)
    (ho : V.RawOrder D W S U ε M c H H' Z Z') :
    RingOrder D S U M c u (V.test W S) Z ν := by
  apply ring_order_of_limits
  intro s hs
  obtain ⟨J,R,hj,hr,ht⟩ := V.endpoint_limits D hu hb hm hc W hS hh hk hε he hν
    (one_test (ring_meas hs)) (Z (oneSet s))
  let r := fun n => rawRead D S U (ε n) M (V.test W S (oneSet s)) c (H n) (Z (oneSet s))
  let t := fun n => rawRead D S U (ε n) M (heatTest S (oneSet s)) c (H' n) (Z' (oneSet s))
  let cut := fun (q : ℕ → Ω → ℝ) (n : ℕ) => if ε n ≤ M then q n else 0
  have ec (q : ℕ → Ω → ℝ) : ∀ᶠ n in atTop, q n =ᵐ[P] cut q n := by
    filter_upwards [he.eventually (gt_mem_nhds hm)] with n hn
    exact EventuallyEq.of_eq (ite_eq_left hn.le).symm
  refine ⟨J,R,cut r,cut t,hj,hr.congr' (ec r) EventuallyEq.rfl,
    ht.congr' (ec t) EventuallyEq.rfl,?_⟩
  intro n
  by_cases hn : ε n ≤ M
  · simp only [cut,ite_eq_left hn]
    exact ho s hs n hn
  simp [cut,hn]

end Window
end Unified.Theory10
