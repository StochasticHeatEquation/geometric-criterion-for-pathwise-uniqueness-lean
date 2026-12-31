import L44.ReadTerms

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

def cost (a : Index) (δ : ℝ) : ℝ := ∫ z in Ioi δ, z ∂marks a

def rate (a : Index) (δ L : ℝ) : ℝ := cost a δ * L + 1

def rebate (a : Index) (δ L : ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω)
    (p : ℝ≥0 × ℝ) : ℝ := rate a δ L - cost a δ * c p.1 ω p.2

theorem cost_nonneg (a : Index) (hd : 0 < δ) : 0 ≤ cost a δ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact (hd.trans hz).le

theorem rate_pos (a : Index) (hd : 0 < δ) (hL : 0 ≤ L) : 0 < rate a δ L :=
  add_pos_of_nonneg_of_pos (mul_nonneg (cost_nonneg a hd) hL) one_pos

include hc in
omit [IsProbabilityMeasure P] in
theorem rebate_bounds (a : Index) (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (ω : Ω) (p : ℝ≥0 × ℝ) :
    0 ≤ rebate a δ L c ω p ∧ rebate a δ L c ω p ≤ rate a δ L := by
  have hm := cost_nonneg a hd
  exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hc.bound p.1 ω p.2)) hm).trans
      (le_add_of_nonneg_right zero_le_one)),sub_le_self _ (mul_nonneg hm (hn ..))⟩

def remainder (a : Index) (δ L : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) (f : Test) (p : ℝ≥0 × ℝ) : ℝ :=
  rebate a δ L c ω p * vecTest u ω p * f p

def residual (a : Index) (δ L : ℝ) (S : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) (f : Test) : ℝ :=
  ∫ p, remainder a δ L c u ω f p ∂box S univ

include hc in
omit [IsProbabilityMeasure P] in
theorem remainder_mem {f : Test} {ω : Ω} (a : Index) (hd : 0 < δ)
    (hn : ∀ t ω x, 0 ≤ c t ω x) (hp : PredictableField F v)
    (hi : Integrable (vecTest v ω) (box S univ))
    (hm : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1) :
    Integrable (remainder a δ L c v ω f) (box S univ) := by
  have hmc : Measurable (vecTest c ω) := (vec_meas hc.pred).comp measurable_prodMk_left
  have hmv : Measurable (vecTest v ω) := (vec_meas hp).comp measurable_prodMk_left
  have hmr : Measurable (rebate a δ L c ω) :=
    measurable_const.sub (measurable_const.mul hmc)
  refine (hi.norm.const_mul (rate a δ L)).mono' ((hmr.mul hmv).mul hm).aestronglyMeasurable ?_
  filter_upwards with p
  have he := rebate_bounds hc a hd hn ω p
  simp only [remainder,norm_mul,Real.norm_of_nonneg he.1]
  exact (mul_le_of_le_one_right (mul_nonneg he.1 (norm_nonneg _)) (hb p)).trans
    (mul_le_mul_of_nonneg_right he.2 (norm_nonneg _))

include hc in
omit [IsProbabilityMeasure P] in
theorem residual_le {f g : Test} (a : Index) (hd : 0 < δ)
    (hn : ∀ t ω x, 0 ≤ c t ω x) (hp : PredictableField F v)
    (hi : ∀ᵐ ω ∂P, Integrable (vecTest v ω) (box T univ))
    (h : TestPair f g) (hS : S ≤ T) (ho : stripOrder P T u v) :
    ∀ᵐ ω ∂P, PosLe (residual a δ L S c u ω f) (residual a δ L S c v ω g) := by
  filter_upwards [hi,ho] with ω hω hle
  apply PosLe.integral _ (remainder_mem hc a hd hn hp
    (hω.mono_measure (box_mono hS _)) h.gm h.gb)
  filter_upwards [ae_mono (box_mono hS univ) hle] with p e
  have hm := (rebate_bounds hc a hd hn ω p).1
  exact PosLe.times (PosLe.times ⟨hm,le_rfl⟩ e) (h.le p)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.rebate_bounds
#print axioms Unified.DotTakeover.L44.remainder_mem
#print axioms Unified.DotTakeover.L44.residual_le
