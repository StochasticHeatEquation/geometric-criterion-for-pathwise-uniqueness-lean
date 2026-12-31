import PhysicalStage27
import Unified.LinearInputs16.AnalyticEntry
import Unified.Theory10.KilledDual

/- Source-time conventions for the B115 field and its state pairing.
   All row identities used below allow a singular law in the starting point. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.Physical27
open Unified.LinearInputs16 Unified.Theory10 SHEUnified.R2
open Unified.Conv
open scoped Unified.Conv

variable (D : Domain) (hD : ValidDomain D)

def emit (T : ℝ≥0) (q : ℝ≥0 × ℝ) (p : Point) :=
  if (q.1:ℝ) < p.1 ∧ p.1 < (T:ℝ) then
    analyticKernel D (p.1-q.1) q.2 p.2 else 0

def paired (t : ℝ≥0) (f : ℝ → ℝ) (q : ℝ≥0 × ℝ) :=
  if q.1 = t then f q.2 else
    ∫ x, analyticKernel D ((t:ℝ)-q.1) q.2 x * f x

include hD in
theorem point_pair {t : ℝ≥0} {q : ℝ≥0 × ℝ}
    (hq : q ∈ Iic t ×ˢ spatialDomain D) (f : ℝ → ℝ) :
    stableTest D t f q = paired D t f q := by
  rcases q with ⟨s,y⟩
  have he : s ≤ t := hq.1
  rcases he.eq_or_lt with he|he
  · subst s
    simp only [paired,if_true,canonical_test_zero,indicator_of_mem hq.2]
  · simp only [paired,if_neg he.ne,canonical_test_analytic D hD he f y]

include hD in
theorem closed_source (t : ℝ≥0) (f : ℝ → ℝ) (R : FiniteMeasure (ℝ≥0 × ℝ)) :
    (∫ q in Iic t ×ˢ spatialDomain D, stableTest D t f q ∂R.toMeasure) =
    ∫ q in Iic t ×ˢ spatialDomain D, paired D t f q ∂R.toMeasure := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=R.toMeasure)
    (measurableSet_Iic.prod (spatialDomain_meas D))] with q hq
  exact point_pair D hD hq f

include hD in
theorem closed_start (t : ℝ≥0) (f : ℝ → ℝ) (μ : FiniteMeasure ℝ) :
    (∫ y in spatialDomain D, stableTest D t f (0,y) ∂μ.toMeasure) =
    ∫ y in spatialDomain D, paired D t f (0,y) ∂μ.toMeasure := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=μ.toMeasure) (spatialDomain_meas D)] with y hy
  exact point_pair D hD (q:=(0,y)) ⟨show (0:ℝ≥0) ≤ t from bot_le,hy⟩ f

include hD in
theorem point_field (T : ℝ≥0) (q : ℝ≥0 × ℝ) (g : Space) :
    ⟪g,(stableHeat D).atom T q.1 q.2⟫ =
      ∫ p, emit D T q p * g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [stable_atom_analytic D hD T q.1 q.2] with p hp
  simp only [hp,emit,Real.inner_apply,mul_comm]

include hD in
theorem source_inner (T : ℝ≥0) (R : FiniteMeasure (ℝ≥0 × ℝ)) (g : Space) :
    ⟪g,Unified.Group16Stop.source (stableHeat D) T (spatialDomain D) R⟫ =
      ∫ q in (univ : Set ℝ≥0) ×ˢ spatialDomain D,
        ∫ p, emit D T q p * g p ∂volume ∂R.toMeasure := by
  let A := stableHeat D
  let M := R.toMeasure.restrict ((univ : Set ℝ≥0) ×ˢ spatialDomain D)
  obtain ⟨B,hB⟩ := Unified.Conv.atom_bdd T
  have hi : Integrable (fun q : ℝ≥0 × ℝ => A.atom T q.1 q.2) M := by
    refine (integrable_const (μ:=M) B).mono' (A.meas T).aestronglyMeasurable ?_
    filter_upwards with q
    refine le_trans ?_ (hB q.1 q.2)
    rw [Lp.norm_def,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne
      (eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable (A.dom T q.1 q.2))
  change ⟪g,∫ q, A.atom T q.1 q.2 ∂M⟫ = _
  rw [← integral_inner hi]
  exact integral_congr_ae (ae_of_all _ fun q => point_field D hD T q g)

include hD in
theorem past_source_inner (T t : ℝ≥0) (R : FiniteMeasure (ℝ≥0 × ℝ)) (g : Space) :
    ⟪Unified.Theory10.past t g,
        Unified.Group16Stop.source (stableHeat D) T (spatialDomain D) R⟫ =
      ∫ q in Iic t ×ˢ spatialDomain D,
        ∫ p, emit D T q p * Unified.Theory10.past t g p ∂volume ∂R.toMeasure := by
  rw [Unified.Group16Stop.source_read]
  exact integral_congr_ae (ae_of_all _ fun q => point_field D hD T q _)

theorem point_field_at {q : ℝ≥0 × ℝ} {p : Point} (T : ℝ≥0)
    (h : p.1 ≤ (q.1:ℝ)) : emit D T q p = 0 :=
  if_neg fun a => (not_lt_of_ge h) a.1

/- At t, use the original test on each impulse exactly at t. This identity
    holds before forming any expectation or choosing a random atom. -/
include hD in
theorem finite_impulses {ι : Type*} (I : Finset ι) (r : ι → ℝ≥0)
    (μ : ι → FiniteMeasure ℝ) (t : ℝ≥0) (f : ℝ → ℝ) :
    (∑ i ∈ I, if r i ≤ t then
      ∫ y in spatialDomain D, stableTest D t f (r i,y) ∂(μ i).toMeasure else 0) =
    (∑ i ∈ I, if r i < t then
      ∫ y in spatialDomain D, (∫ x, analyticKernel D ((t:ℝ)-r i) y x * f x)
        ∂(μ i).toMeasure else 0) +
    ∑ i ∈ I, if r i = t then ∫ y in spatialDomain D, f y ∂(μ i).toMeasure else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (r i) t with hh|hh|hh
  · simp only [if_pos hh.le,if_pos hh,if_neg hh.ne,add_zero]
    exact integral_congr_ae (ae_of_all _ fun y => canonical_test_analytic D hD hh f y)
  · simp only [hh,if_pos le_rfl,if_neg (lt_irrefl t),if_pos rfl,zero_add]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μ i).toMeasure) (spatialDomain_meas D)] with y hy
    rw [canonical_test_zero,indicator_of_mem hy]
  · simp only [if_neg hh.not_ge,if_neg hh.not_gt,if_neg hh.ne',zero_add]

end Unified.Physical27
