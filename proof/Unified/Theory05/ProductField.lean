import Unified.Theory05.WalshJoint

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

namespace Tilt

def family (K : Field Ω) (B : Fin d → NoiseSet) : Fin (d+1) → Field Ω :=
  Fin.cases K (fun i => mask (B i))

def coeff (c : Fin d → ℝ) (a : ℝ) : Fin (d+1) → ℝ :=
  Fin.cases 1 (fun i => a * c i)

variable {K : Field Ω} (B : Fin d → NoiseSet) (p : PredictableField F K)
  (l : LocallySquareIntegrable P K)

include p in
theorem pred : ∀ i, PredictableField F (family K B i) :=
  Fin.cases p (fun i => mask_pred F (B i))

include l in
theorem loc (G : Filtration ℝ≥0 m) : ∀ i, LocallySquareIntegrable P (family K B i) :=
  Fin.cases l (fun i => mask_local G P (B i))

def pairing (K : Field Ω) (B : Fin d → NoiseSet) (c : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∑ i, c i * cov (mask (B i)) K t ω

include p in
theorem gram (c : Fin d → ℝ) (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    gramPath (family K B) (coeff c a) (coeff c a) t ω =
      energy K t ω + 2 * a * pairing K B c t ω + a^2 * quad (clock B) c t := by
  have hk : cov K K t ω = energy K t ω := by rw [energy_eq p]; simp only [cov,sq]
  have hh (i) : cov K (mask (B i)) t ω = cov (mask (B i)) K t ω := by
    simp only [cov,mul_comm (readAt K ω _) (readAt (mask (B i)) ω _)]
  simp only [gramPath,Fin.sum_univ_succ,family,coeff,Fin.cases_zero,Fin.cases_succ,
    hh,hk,cov_mask,Finset.sum_add_distrib]
  have h₁ : (∑ i, (1:ℝ) * (a * c i) * cov (mask (B i)) K t ω) =
      a * pairing K B c t ω := by
    simp [pairing,Finset.mul_sum,mul_assoc]
  have h₂ : (∑ i, a * c i * 1 * cov (mask (B i)) K t ω) =
      a * pairing K B c t ω := by simp [pairing,Finset.mul_sum,mul_assoc]
  have h₃ : (∑ i, ∑ j, a * c i * (a * c j) * clock B i j t) =
      a^2 * quad (clock B) c t := by
    simp only [quad,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h₁,h₂,h₃]
  ring

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

theorem linear (sc : Scalar W) (c : Fin d → ℝ) (a : ℝ) (t : ℝ≥0) :
    localIntegral W (pred_mix (pred B p) (coeff c a)) (local_mix (pred B p) (loc B l F) (coeff c a)) t
      =ᵐ[P] fun ω => localIntegral W p l t ω + a * project (observations W B) c t ω := by
  obtain ⟨τ,hτ,hg⟩ := common (pred B p) (loc B l F)
  filter_upwards [hτ.tendsto_top,ae_all_iff.mpr fun n =>
    stopped_mix sc (pred B p) (loc B l F) (coeff c a) (hτ.isStoppingTime n) (hg n) t] with ω ht he
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have hw := he n
  rw [stoppedProcess_eq_of_le hn.le,stoppedProcess_eq_of_le hn.le] at hw
  rw [hw]
  simp only [project,Fin.sum_univ_succ,coeff,Fin.cases_zero,Fin.cases_succ,one_mul,
    Finset.mul_sum,← mul_assoc]
  rfl

end Tilt
end Theory05.Walsh
