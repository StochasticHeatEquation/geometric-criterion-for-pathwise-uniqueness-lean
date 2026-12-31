import Unified.Local17.PhysicalMoment
import Unified.Local17.BoxSequence
import Mathlib.Analysis.Subadditive

/-! Existence of the root limit of the actual weighted iterates. Fekete's
multiplicative lemma allows a vanishing norm at some power. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def growth (P : Kernel State State) (n : ℕ) := weightedNorm V ((act P)^[n] V)
def radius (P : Kernel State State) :=
  sInf ((fun n : ℕ => growth P n ^ (n : ℝ)⁻¹) '' Ici 1)

theorem growth_nonneg (P : Kernel State State) (n : ℕ) : 0 ≤ growth P n :=
  Real.iSup_nonneg fun μ => div_nonneg (abs_nonneg _) (weight_pos yp zn (1/4) 8 μ).le

theorem growth_submultiplicative {P : Kernel State State} {B : ℝ}
    (bp : 0 ≤ B) (iv : ∀ μ, Integrable V (P μ)) (step : ∀ μ, act P V μ ≤ B * V μ) :
    Submultiplicative (growth P) := by
  let _ : Nonempty State := inhabited_state
  have hv : ∀ μ, 0 < V μ := weight_pos yp zn (1/4) 8
  have mv : Measurable V := measurable_weight my mz (1/4) 8
  have it := iterate_bound mv (fun μ => (hv μ).le) (fun _ => le_rfl) iv bp step
  have hn (n) : HasWeightedNorm V ((act P)^[n] V) (growth P n) := by
    apply isLUB_ciSup
    refine ⟨B ^ n, ?_⟩
    rintro _ ⟨μ,rfl⟩
    have h := ((it n).2 μ).1
    exact (div_le_iff₀ (hv μ)).mpr ((abs_of_nonneg h.1).le.trans h.2)
  have bound (n μ) := (le_abs_self _).trans ((hn n).bound hv μ)
  intro m n
  apply (hn (m+n)).2
  rintro _ ⟨μ,rfl⟩
  change |(act P)^[m+n] V μ| / V μ ≤ growth P m * growth P n
  rw [abs_of_nonneg ((it (m+n)).2 μ).1.1, Function.iterate_add_apply,
    div_le_iff₀ (hv μ), mul_comm (growth P m), mul_assoc]
  have cmp := iterate_compare (P := P) ((it n).1) (fun x => ((it n).2 x).1.1)
    (fun i x => ((it i).2 x).2) (bound n) m μ
  exact cmp.1.trans (mul_le_mul_of_nonneg_left (bound m μ) (growth_nonneg P n))

variable {K : Law} {k b q M : ℝ}

theorem drift_step (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hq : 0 ≤ q)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ q * V μ) :
    (∀ μ, Integrable V (transition K k b μ)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ μ, act (transition K k b) V μ ≤ D * V μ := by
  obtain ⟨sub,iy,mean⟩ := act_bound hb law k
  have cp := mul_pos (Real.rpow_pos_of_pos hb.1 (-k)) (price_pos hb.1)
  obtain ⟨B,bp,d⟩ := box_drift sub iy hm hq cp (exponent_mem hb) mean off
  obtain ⟨A,ap,bj⟩ := probe_main
  have iv : ∀ μ, Integrable V (transition K k b μ) := integrable_weight my mz yp zn sub iy
    (p := 1/4) (by constructor <;> norm_num) 8
  have hv (μ) : 0 ≤ V μ := (weight_pos yp zn (1/4) 8 μ).le
  refine ⟨iv,q+B*A,by positivity, fun μ => ?_⟩
  have u := d μ
  have fj : 0 ≤ J μ := (probe_bounds (zn μ)).1
  rw [← ofReal_integral_eq_lintegral_ofReal (iv μ) (ae_of_all _ hv),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hq (hv μ)) (mul_nonneg bp.le fj))] at u
  rw [add_mul, mul_assoc]
  exact u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bj μ) bp.le))

theorem radius_limit (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hq : 0 ≤ q)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ q * V μ) :
    radiusLimit (transition K k b) (radius (transition K k b)) := by
  obtain ⟨iv,_,bp,step⟩ := drift_step hb law hm hq off
  exact (growth_submultiplicative bp iv step).tendsto_lim (growth_nonneg _)

theorem exponent_of_radius {r : ℝ} (hb : b ∈ Ioo (0:ℝ) 1)
    (low : b ^ (1/2 : ℝ) ≤ r) (high : r ≤ 1) :
    Real.log r / Real.log b ∈ Icc (0:ℝ) (1/2) ∧ b ^ (Real.log r / Real.log b) = r ∧
      b ^ (3/2 : ℝ) < r := by
  have rp := (Real.rpow_pos_of_pos hb.1 (1/2)).trans_le low
  have bn := Real.log_neg hb.1 hb.2
  have l := Real.log_le_log (Real.rpow_pos_of_pos hb.1 (1/2)) low
  rw [Real.log_rpow hb.1] at l
  refine ⟨⟨div_nonneg_of_nonpos (Real.log_nonpos rp.le high) bn.le,
    (div_le_iff_of_neg bn).mpr l⟩, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hb.1, mul_div_cancel₀ _ bn.ne, Real.exp_log rp]
  · exact (Real.rpow_lt_rpow_of_exponent_gt hb.1 hb.2 (by norm_num : (1/2:ℝ)<3/2)).trans_le low

end Unified.Local17.Physical
