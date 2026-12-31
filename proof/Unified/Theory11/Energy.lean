import Unified.Theory11.Band
import Unified.Theory11.Maximal
import Unified.Theory11.Existence

noncomputable section
open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {D : Finset ℤ}

def rate (α : Index) (P : Model D) (B : ℝ≥0) (r : ℝ) :=
  (B : ℝ)^2 / P.l^2 * (P.l * moment α (Ioc 0 r))

lemma rate_nonneg (α : Index) (P : Model D) (B : ℝ≥0) (r : ℝ) :
    0 ≤ rate α P B r :=
  mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg P.hl.le (integral_nonneg (fun _ => sq_nonneg _)))

def charge (P : Model D) (B : ℝ≥0) (s t : ℝ≥0) (i : ↥D) (r : ℝ) (R : Ω → ℝ)
    (p : Ω × Point) := ((B : ℝ)^2 / P.l^2 * R p.1) *
      slab s t (cell P i) P.l (Ioc 0 r) p.2

lemma charge_integral (α : Index) (P : Model D) (B : ℝ≥0)
    {s t : ℝ≥0} (hs : s ≤ t) (i : ↥D) {r : ℝ} (hr : 0 ≤ r)
    {R : Ω → ℝ} (hR : Integrable R μ) :
    Integrable (charge P B s t i r R) (μ.prod (intensity α)) ∧
    (∫ p, charge P B s t i r R p ∂μ.prod (intensity α)) =
      ((t : ℝ) - s) * rate α P B r * ∫ ω, R ω ∂μ := by
  have hsquare : IntegrableOn (fun z : ℝ => z ^ 2) (Ioc 0 r) (marks α) := by
    rcases hr.eq_or_lt with h|h
    · subst r; simp
    · let : NullSingletonClass (marks α) := by unfold marks; infer_instance
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact small_square α h
  obtain ⟨hi,he⟩ := slab_integral α hs (cell P i) P.l P.hl measurableSet_Ioc hsquare
  refine ⟨(hR.const_mul _).mul_prod hi, ?_⟩
  unfold charge rate
  rw [integral_prod_mul (fun ω => (B:ℝ)^2 / P.l^2 * R ω)
    (slab s t (cell P i) P.l (Ioc 0 r)), integral_const_mul, he]
  ring

def gap (P : Model D) (s t : ℝ≥0) (δ ε M : ℝ) (i : ↥D)
    (v w : Ω → ℝ≥0 → State D) (p : Ω × Point) : ℝ :=
  noise P s t δ M i (fun q => v p.1 q.1 i) p.2 -
  noise P s t ε M i (fun q => w p.1 q.1 i) p.2

/-- The same atom is used by both levels. In the extra band the fine
coefficient is compared to zero. No inverse power of the lower cutoff occurs. -/
theorem gap_budget (P : Model D) (α : Index) {B : ℝ≥0} (hb : LipschitzWith B P.b)
    {s t : ℝ≥0} (hs : s ≤ t) {δ ε M : ℝ} (hd : 0 ≤ δ) (he : δ ≤ ε) (hM : ε < M)
    (i : ↥D) {v w : Ω → ℝ≥0 → State D} {R S : Ω → ℝ}
    (hR : Integrable R μ) (hS : Integrable S μ)
    (henv : ∀ᵐ ω ∂μ, 0 ≤ R ω ∧ 0 ≤ S ω ∧ ∀ u ∈ Ioc s t,
      (v ω u i - w ω u i)^2 ≤ R ω ∧ (v ω u i)^2 ≤ S ω)
    (hg : MemLp (gap P s t δ ε M i v w) 2 (μ.prod (intensity α))) :
    (∫ p, gap P s t δ ε M i v w p ^ 2 ∂μ.prod (intensity α)) ≤
      ((t:ℝ) - s) * rate α P B M * (∫ ω, R ω ∂μ) +
      ((t:ℝ) - s) * rate α P B ε * (∫ ω, S ω ∂μ) := by
  obtain ⟨hi,h1⟩ := charge_integral α P B hs i ((hd.trans he).trans hM.le) hR
  obtain ⟨hj,h2⟩ := charge_integral α P B hs i (hd.trans he) hS
  rw [← h1, ← h2, ← integral_add hi hj]
  apply integral_mono_ae hg.integrable_sq (hi.add hj)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae henv] with p hp
  exact noise_square P hd he hM i hb _ _ p.2 hp.1 hp.2.1
    (fun h => (hp.2.2 _ h).1) (fun h => (hp.2.2 _ h).2)

theorem gap_max (P : Model D) (N : MarkedPRM α μ F) {B : ℝ≥0} (hb : LipschitzWith B P.b)
    {s t : ℝ≥0} (hs : s ≤ t) {δ ε M : ℝ} (hd : 0 ≤ δ) (he : δ ≤ ε) (hM : ε < M)
    (i : ↥D) {v w : Ω → ℝ≥0 → State D} {R S : Ω → ℝ}
    (hR : Integrable R μ) (hS : Integrable S μ)
    (henv : ∀ᵐ ω ∂μ, 0 ≤ R ω ∧ 0 ≤ S ω ∧ ∀ u ∈ Ioc s t,
      (v ω u i - w ω u i)^2 ≤ R ω ∧ (v ω u i)^2 ≤ S ω)
    (hp : MarkedPredictable F (gap P s t δ ε M i v w))
    (hg : MemLp (gap P s t δ ε M i v w) 2 (μ.prod (intensity α)))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    {Z : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂μ, IsCadlag (fun u => Z u ω))
    (hz : ∀ u, Z u =ᵐ[μ] N.process (hp.stopped hτ) (stopped_memLp hτ hg) u) :
    ∃ E : Ω → ℝ, Integrable E μ ∧ (∀ ω, 0 ≤ E ω) ∧
      (∀ᵐ ω ∂μ, ∀ u ≤ t, Z u ω ^ 2 ≤ E ω) ∧
      (∫ ω, E ω ∂μ) ≤ 4 * (((t:ℝ) - s) * rate α P B M * (∫ ω, R ω ∂μ) +
        ((t:ℝ) - s) * rate α P B ε * (∫ ω, S ω ∂μ)) := by
  obtain ⟨E,hE,h0,hz',hi⟩ := stopped_maximal F N hp hg hτ hc hz t
  refine ⟨E,hE,h0,hz',hi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  exact (setIntegral_le_integral hg.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans
    (gap_budget P α hb hs hd he hM i hR hS henv hg)

#print axioms gap_max
end Unified.Theory11
