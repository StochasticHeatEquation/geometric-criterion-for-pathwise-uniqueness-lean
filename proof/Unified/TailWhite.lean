import Unified.TailLift
import Unified.TailGCoords
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open scoped InnerProductSpace
variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (b : HilbertBasis ι ℝ E) {r T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ → E}

open SheTheorem
variable [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  (W : WhiteNoise P F) (h : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞)
  {M : ℝ≥0 → Ω → E} {G : Set Ω}

def Walsh (W : WhiteNoise P F) (b : HilbertBasis ι ℝ E) (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞) (M : ℝ≥0 → Ω → E) : Prop :=
  Adapted F M ∧ (∀ ω, Continuous (fun t => M t ω)) ∧
    ∀ᵐ ω ∂P, ∀ i t, ⟪b i,M t ω⟫_ℝ = gaussCoord W b h hf i t ω

theorem walsh_exists : ∃ M, Walsh W b h hf M := by
  obtain ⟨M,hm,_,he,hc⟩ := lift_coords b h (by norm_num : (0:ℝ) < 2) hf
    (gaussCoord W b h hf) (gaussCoord_adapted W b h hf)
    (fun i ω => (gaussCoord_continuous W b h hf i ω).isCadlag)
    (C:=3) (by norm_num) (L:=fun ε => ENNReal.ofReal (ε^2)) (fun ε hε => by positivity)
    (fun u t _ hε => gaussCoord_probability W b h hf u t hε)
  exact ⟨M,hm,hc (gaussCoord_continuous W b h hf),he⟩

variable {W b h hf}

theorem Walsh.zero (j : Walsh W b h hf M) : ∀ᵐ ω ∂P, ∀ s ≤ r, M s ω = 0 :=
  zero_of_coords b j.2.2 (gaussCoord_zero W b h hf)

theorem Walsh.unique {N : ℝ≥0 → Ω → E} (j : Walsh W b h hf M) (k : Walsh W b h hf N) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  filter_upwards [j.2.2,k.2.2] with ω hj hk t
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hj,hk]

theorem Walsh.gaussian_maximal_clock (j : Walsh W b h hf M)
    (hG : MeasurableSet[F r] G) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω in G, maximum r T M ω ^ q ∂P) ≤
      ENNReal.ofReal (gaussConst q) * ∫⁻ ω in G, clock 2 r T H ω ^ (q/2) ∂P := by
  have hp : (fun ω => maximum r T M ω ^ q) =ᵐ[P.restrict G] fun ω => peak (size M) T ω ^ q :=
    ae_restrict_of_ae ((maximum_eq j.zero T).pow_const q)
  rw [lintegral_congr_ae hp]
  exact transfer_moment b (gaussCoord_adapted W b h hf)
    (fun i ω => (gaussCoord_continuous W b h hf i ω).isCadlag)
    j.2.2 hq (fun u => gaussCoord_moment W b h hf u hG hq)

theorem Walsh.tail (j : Walsh W b h hf M) {l : ℝ} (hl : 0 < l) :
    P {ω | ENNReal.ofReal l < maximum r T M ω} ≤ 3 *
      ∫⁻ ω, min 1 (clock 2 r T H ω / ENNReal.ofReal (l^2)) ∂P := by
  refine (measure_mono_ae (show {ω | ENNReal.ofReal l < maximum r T M ω} ≤ᵐ[P]
    univ ∩ {ω | ENNReal.ofReal l < peak (size M) T ω} from ?_)).trans
      (transfer_prob b j.2.2 hl ?_)
  · filter_upwards [maximum_eq j.zero T] with ω hw
    simp [hw]
  · intro u
    rw [univ_inter]
    refine (gaussCoord_probability W b h hf u T hl).trans (mul_le_mul_right ?_ _)
    exact lintegral_mono fun ω => min_le_min le_rfl (ENNReal.div_le_div_right
      (clock_mono (by norm_num) (project_le b u) r T ω) _)

end Unified.Tail
