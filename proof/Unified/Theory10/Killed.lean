import Unified.Theory10.CapStates
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

open MeasureTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Conv
open scoped Unified.Conv

/-- A jointly measurable space-time density. The common occupation
measure can include time and the Brownian trajectory. Killing amounts
to retaining only observations made before exit. -/
structure KilledDensity (W : Type*) [MeasurableSpace W] where
  k : ℝ≥0 → (ℝ≥0 × ℝ) → (ℝ × ℝ) → ℝ
  meas : ∀ T, Measurable (Function.uncurry (k T))
  occupation : ℝ≥0 → (ℝ≥0 × ℝ) → Measure W
  obs : ℝ≥0 → (ℝ≥0 × ℝ) → W → (ℝ × ℝ)
  alive : ℝ≥0 → (ℝ≥0 × ℝ) → Set W
  free : ∀ T q B, MeasurableSet B →
    (∫⁻ p in B, ‖Conv.atom T q.1 q.2 p‖ₑ ∂volume) = occupation T q (obs T q ⁻¹' B)
  killed : ∀ T q B, MeasurableSet B →
    (∫⁻ p in B, ‖k T q p‖ₑ ∂volume) = occupation T q (alive T q ∩ obs T q ⁻¹' B)

namespace KilledDensity
variable {W : Type*} [MeasurableSpace W] (D : KilledDensity W)

theorem section_meas (T : ℝ≥0) (q : ℝ≥0 × ℝ) : Measurable (D.k T q) :=
  (D.meas T).comp measurable_prodMk_left

theorem dominated (T : ℝ≥0) (q : ℝ≥0 × ℝ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ‖D.k T q p‖ ≤ ‖Conv.atom T q.1 q.2 p‖ := by
  have he : (fun p => ‖D.k T q p‖ₑ) ≤ᵐ[volume] (fun p => ‖Conv.atom T q.1 q.2 p‖ₑ) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (D.section_meas T q).eNorm
    intro B hB _
    rw [D.killed T q B hB,D.free T q B hB]
    exact measure_mono inter_subset_right
  filter_upwards [he] with p hp
  simpa only [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using hp

theorem square (T : ℝ≥0) (q : ℝ≥0 × ℝ) : MemLp (D.k T q) 2 volume :=
  (Lp.memLp (Conv.atom T q.1 q.2)).mono (D.section_meas T q).aestronglyMeasurable (D.dominated T q)

def atom (T : ℝ≥0) (q : ℝ≥0 × ℝ) : Space := (D.square T q).toLp _

theorem read (T : ℝ≥0) (x : Space) : Measurable (fun q => ⟪x,D.atom T q⟫) := by
  have h : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ × ℝ => D.k T z.1 z.2 * x z.2) :=
    (D.meas T).mul ((Lp.stronglyMeasurable x).measurable.comp measurable_snd)
  have e : (fun q => ⟪x,D.atom T q⟫) =
      (fun q => ∫ p, D.k T q p * x p ∂volume) := by
    funext q
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(D.square T q).coeFn_toLp] with p hp
    simp [atom,hp,mul_comm]
  rw [e]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_atom (T : ℝ≥0) : Measurable (D.atom T) := by
  classical
  obtain ⟨w,hw⟩ := exists_seq_tendsto (atTop : Filter (Finset Conv.indices))
  apply measurable_of_tendsto_metrizable (f := fun n q =>
    ∑ i ∈ w n, (Conv.basis.repr (D.atom T q)) i • Conv.basis i)
  · intro n
    apply Finset.measurable_fun_sum
    intro i _
    simp only [HilbertBasis.repr_apply_apply]
    exact (D.read T (Conv.basis i)).smul measurable_const
  exact tendsto_pi_nhds.mpr fun q => (Conv.basis.hasSum_repr (D.atom T q)).comp hw

def heat : Heat where
  atom T s y := D.atom T (s,y)
  meas := D.measurable_atom
  dom T s y := by
    filter_upwards [(D.square T (s,y)).coeFn_toLp,D.dominated T (s,y)] with p he hp
    unfold atom
    rw [he]
    exact hp

end KilledDensity
end Unified.Theory10
#print axioms Unified.Theory10.KilledDensity.heat
