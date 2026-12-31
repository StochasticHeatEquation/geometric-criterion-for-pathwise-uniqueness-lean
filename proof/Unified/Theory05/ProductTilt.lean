import Unified.Theory05.ProductField
import Unified.Theory05.ProductStops
import Unified.Theory05.GridIto
import Unified.Theory05.RealPair

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

namespace Tilt
variable {K : Field Ω} (B : Fin d → NoiseSet) (p : PredictableField F K)
  (l : LocallySquareIntegrable P K)

include p in
theorem expansion (hf : ∀ t ω, pathEnergy K t ω ≠ ∞)
    (c : Fin d → ℝ) (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    energy (mix (family K B) (coeff c a)) t ω =
      energy K t ω + 2 * a * pairing K B c t ω + a^2 * quad (clock B) c t := by
  have hg : ∀ i, pathEnergy (family K B i) t ω ≠ ∞ := by
    refine Fin.cases (hf t ω) fun i => ?_
    obtain ⟨x,hx⟩ := (mask_local F (Measure.dirac ω) (B i) t).exists
    exact hx
  rw [← gram B p c a t ω,← gram_eq (pred B p) _ _ t ω hg,
    energy_eq (pred_mix (pred B p) (coeff c a))]
  simp only [cov,sq]

include p in
theorem upper (hf : ∀ t ω, pathEnergy K t ω ≠ ∞)
    {R : ℝ} (hb : ∀ t ω, energy K t ω ≤ R)
    (c : Fin d → ℝ) (a : ℝ) (T : ℝ≥0) :
    ∀ t ≤ T, ∀ ω, energy (mix (family K B) (coeff c a)) t ω ≤
      2 * R + 2 * a^2 * quad (clock B) c T := by
  intro t ht ω
  have hn : 0 ≤ energy (mix (family K B) (coeff c (-a))) t ω := ENNReal.toReal_nonneg
  rw [expansion B p hf] at hn ⊢
  linarith [hb t ω,mul_le_mul_of_nonneg_left (clock_mono B c ht) (sq_nonneg a)]

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

theorem factor (sc : Scalar W) (hf : ∀ t ω, pathEnergy K t ω ≠ ∞)
    (c : Fin d → ℝ) (a : ℝ) (t : ℝ≥0) :
    likelihood W (pred_mix (pred B p) (coeff c a))
      (local_mix (pred B p) (loc B l F) (coeff c a)) t =ᵐ[P] fun ω =>
      likelihood W p l t ω * probe (project (shifted W B K) c) (quad (clock B) c) a t ω := by
  filter_upwards [linear B p l W sc c a t] with ω hw
  simp only [likelihood,probe,hw,expansion B p hf,← Real.exp_add,project,shifted,pairing,
    mul_sub,Finset.sum_sub_distrib]
  congr 1
  ring

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem all_times {X : ℝ≥0 → Ω → ℝ} (hm : ∀ T, Martingale (cap X T) F P) :
    Martingale X F P := by
  constructor
  · intro t
    simpa only [cap,min_self] using (hm t).1 t
  intro s t hst
  simpa only [cap,min_self,min_eq_left hst] using (hm t).condExp_ae_eq hst

theorem exponential (sc : Scalar W) (reg : ContinuousEnergy F P)
    (hf : ∀ t ω, pathEnergy K t ω ≠ ∞) {R : ℝ} (hb : ∀ t ω, energy K t ω ≤ R)
    (δ : ℝ≥0) (hδ : ∀ t, likelihood W p l t =ᵐ[P] cap (likelihood W p l) δ t)
    (c : Fin d → ℝ) (a : ℝ) :
    Martingale (fun t ω => cap (likelihood W p l) δ t ω *
      probe (project (shifted W B K) c) (quad (clock B) c) a t ω) F P := by
  let p' := pred_mix (pred B p) (coeff c a)
  let l' := local_mix (pred B p) (loc B l F) (coeff c a)
  have hm (T : ℝ≥0) : Martingale (cap (likelihood W p' l') T) F P := by
    have hj := joint_of_scalar W p' l' sc B
    have hl := Joint.exponentials W p' l' hj reg Grid.real_ito T
    exact (true_density W p' l' T (upper B p hf hb c a T) hl).1
  apply replace_mg (all_times hm)
  intro t
  exact (factor B p l W sc hf c a t).trans ((hδ t).mul EventuallyEq.rfl)

#print axioms exponential
end Tilt
end Theory05.Walsh
