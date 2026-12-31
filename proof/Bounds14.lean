import Family14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable {b δ L : ℝ} (hl : 0 ≤ L)
local notation "Π₁" => Panel P a b δ L
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

include ha hl
theorem single_est :
    UB (fun v : Π₁ => P.q1 v.r v.x v.h) ∧ UB (fun v : Π₁ => P.q2 v.r v.x v.h) ∧
    UB (fun v : Π₁ => P.rawM v.r v.x v.h id) ∧ UB (fun v : Π₁ => P.rawM v.r v.x v.h tm) ∧
    UB (fun v : Π₁ => P.rawM v.r v.x v.h tg) := by
  have cap := P.cap_p (half_pos ha)
  have hc := P.cp
  have hp (v : Π₁) := ha.trans_le v.inside.1
  have low (v : Π₁) := P.cap_le ha ((half_lt_self ha).trans_le v.inside.1)
  have hg (t : ℝ) : |g t| ≤ 1 := by
    rw [g,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hw (v : Π₁) (y : ℝ) : |P.weight v.h v.x y| ≤ P.cap (a/2) := by
    rw [abs_of_pos (P.wp (hp v) v.x y)]
    exact (P.bounded_weight (hp v) _ _).trans (low v)
  have ht (v : Π₁) (y : ℝ) :
      |P.weight v.h v.x y * (P.coordT v.h v.x y)^2| ≤ P.cap (a/2)*(2*P.c) := by
    rw [abs_of_nonneg (mul_nonneg (P.wp (hp v) _ _).le (sq_nonneg _))]
    exact (P.weighted_sq (hp v) _ _).trans (mul_le_mul_of_nonneg_right (low v) (by positivity))
  refine ⟨⟨P.cap (a/2)*L,by positivity,fun v => massEst v.mass cap.le (hw v)⟩,
    ⟨P.cap (a/2)*L,by positivity,fun v => ?_⟩,
    ⟨P.cap (a/2)*(1+2*P.c)*L,by positivity,fun v => ?_⟩,
    ⟨P.cap (a/2)*(2*P.c)*L,by positivity,fun v => massEst v.mass (by positivity) (ht v)⟩,
    ⟨P.cap (a/2)*(2*P.c)*L,by positivity,fun v => ?_⟩⟩
  · unfold q2
    apply massEst v.mass cap.le
    intro y
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hw v y)
  · unfold rawM
    apply massEst v.mass (by positivity)
    intro y
    rw [abs_mul,abs_of_pos (P.wp (hp v) _ _)]
    exact (P.weighted_abs (hp v) _ _).trans (mul_le_mul_of_nonneg_right (low v) (by positivity))
  · unfold rawM tg
    apply massEst v.mass (by positivity)
    intro y
    rw [← mul_assoc,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (ht v y)

omit ha in
theorem pair_est (k : ℝ → ℝ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ v : Π₁, ∀ p, |P.prodK v.x v.h k p| ≤ B) :
    UB (fun v : Π₁ => P.two v.r v.x v.h k) := by
  refine ⟨B*L*L,by positivity,fun v => ?_⟩
  unfold two
  apply massEst v.mass (by positivity)
  intro y
  rw [← integral_const_mul]
  apply massEst v.mass hb
  intro w
  rw [← mul_assoc]
  exact h v (y,w)

theorem double_est :
    UB (fun v : Π₁ => P.q3 v.r v.x v.h) ∧
    UB (fun v : Π₁ => P.two v.r v.x v.h pairM) ∧ UB (fun v : Π₁ => P.two v.r v.x v.h width) := by
  have hc := P.cp
  have hp (v : Π₁) := ha.trans_le v.inside.1
  have low (v : Π₁) : P.cap v.h ^ 2 ≤ P.cap (a/2)^2 :=
    pow_le_pow_left₀ (P.cap_p (hp v)).le
      (P.cap_le ha ((half_lt_self ha).trans_le v.inside.1)) 2
  have hk (t s : ℝ) : |Unified.Theory08.K t s| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact K_bound _ _
  refine ⟨pair_est P hl _ (P.cap (a/2)^2) (sq_nonneg _) (fun v p => ?_),
    pair_est P hl _ (P.cap (a/2)^2*(4*P.c)) (by positivity) (fun v p => ?_),
    pair_est P hl _ (P.cap (a/2)^2) (sq_nonneg _) (fun v p => ?_)⟩
  · exact (P.prod_bound (hp v) _ p hk).trans (low v)
  · exact (P.prod_m_bound (hp v) _ p).trans (mul_le_mul_of_nonneg_right (low v) (by positivity))
  · exact (P.prod_bound (hp v) _ p width_le).trans (low v)
