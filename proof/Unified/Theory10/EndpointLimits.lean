import Unified.Theory10.WindowIdentify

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

theorem energy_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : ℕ → α → ℝ} {g w : α → ℝ} (hi : Integrable (fun x => w x ^ 2) μ)
    (hm : ∀ n, Measurable (v n)) (hg : Measurable g)
    (hb : ∀ n x, |v n x| ≤ |w x|) (hb' : ∀ x, |g x| ≤ |w x|)
    (ht : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, (v n x - g x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have he : (∫ _ : α, (0:ℝ) ∂μ) = 0 := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun p => 4 * w p ^ 2)
    (fun n => (((hm n).sub hg).pow_const 2).aestronglyMeasurable)
    (hi.const_mul _) ?_ ?_
  · intro n
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (abs_sub _ _).trans (add_le_add (hb n p) (hb' p))
    have e := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,← two_mul,mul_pow,sq_abs] at e
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using e
  filter_upwards with p
  simpa using (((ht p).sub (tendsto_const_nhds (x := g p))).pow 2)

include hu hm hc in
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
/-- Pathwise convergence of the quadratic energies on the capped band.
This supplies the integrable bound before any expectation is taken. -/
theorem capped_energy_limit (a : Index) (hp : PredictableField F u) (hs : Square P S univ u)
    (hk : RegularKernel K) {fs : ℕ → ℝ → ℝ} (h : BP fs φ B) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∫ p, (noiseTest S U M c u (K (fs n)) (ω,p) -
      noiseTest S U M c u (K φ) (ω,p)) ^ 2 ∂intensity a) atTop (𝓝 0) := by
  let b := fun _ : ℝ≥0 × ℝ => B
  have hd := backward_sq (U := U) hc hp hs (φ := b) measurable_const (fun _ => le_rfl)
  filter_upwards [hd] with ω hw
  have hi : Integrable (fun p => noiseTest S U M c u b (ω,p) ^ 2) (intensity a) :=
    small_energy hu hm a (vecTest (stateRead (backward c b) u) ω) hw
  have hmeas (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun p => noiseTest S U M c u (K g) (ω,p)) :=
    (part_pred hu (V := Ioc 0 M) measurableSet_Ioc (T := S)
      (read_pred hc hp (hk.meas hg))).measurable.comp measurable_prodMk_left
  exact energy_dominated (v := fun n p => noiseTest S U M c u (K (fs n)) (ω,p))
    (g := fun p => noiseTest S U M c u (K φ) (ω,p))
    (w := fun p => noiseTest S U M c u b (ω,p)) hi
    (fun n => hmeas _ (h.meas n)) (hmeas _ h.target)
    (fun n p => noise_bound (hk.bound (h.bound n)) S U M c u (ω,p))
    (fun p => noise_bound (hk.bound h.upper) S U M c u (ω,p))
    (fun p => (regular_noise hk S U M c u (ω,p)).limit h)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem ordered_limits {r t : ℕ → Ω → ℝ} {x y : Ω → ℝ}
    (hr : TendstoInMeasure P r atTop x) (ht : TendstoInMeasure P t atTop y)
    (ho : ∀ n, ∀ᵐ ω ∂P, 0 ≤ r n ω ∧ r n ω ≤ t n ω) :
    ∀ᵐ ω ∂P, 0 ≤ x ω ∧ x ω ≤ y ω := by
  obtain ⟨k,hk,he⟩ := hr.exists_seq_tendsto_ae
  have ht' : TendstoInMeasure P (fun n => t (k n)) atTop y :=
    fun ε hε => (ht ε hε).comp hk.tendsto_atTop
  obtain ⟨l,hl,hf⟩ := ht'.exists_seq_tendsto_ae
  filter_upwards [he,hf,ae_all_iff.mpr ho] with ω ha hb hw
  exact ⟨ge_of_tendsto ha (Eventually.of_forall fun n => (hw (k n)).1),
    le_of_tendsto_of_tendsto (ha.comp hl.tendsto_atTop) hb
      (Eventually.of_forall fun n => (hw (k (l n))).2)⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem ring_order_of_limits
    (h : ∀ s ∈ ringSets, ∃ J R, ∃ r t : ℕ → Ω → ℝ,
      PairAt D U S M (K (oneSet s)) c u (Z (oneSet s)) J R ∧
      TendstoInMeasure P r atTop R ∧ TendstoInMeasure P t atTop (evaluate ν (oneSet s)) ∧
      ∀ n, ∀ᵐ ω ∂P, 0 ≤ r n ω ∧ r n ω ≤ t n ω) :
    RingOrder D S U M c u K Z ν := by
  intro s hs
  obtain ⟨J,R,r,t,hj,hr,ht,ho⟩ := h s hs
  exact ⟨J,R,hj,ordered_limits hr ht ho⟩

end Unified.Theory10
