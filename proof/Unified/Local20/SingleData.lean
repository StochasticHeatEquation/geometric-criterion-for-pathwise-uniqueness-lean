import Unified.Local20.SingleBuild
import Unified.Local20.CapDensity
import Unified.Local20.InitialHeat

/-! Localized finite-measure starts and nonnegative adapted densities.
The discount is chosen before selecting the lower cut or the input data. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
variable {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Field}

omit [F.IsRightContinuous] in
theorem known_data (η : ℝ≥0) (hξ : Measurable[F 0] ξ) (hq : Cap.Density P F q) :
    Known F (base η (Cap.data ξ q)) := by
  have h := known_mix η hq.meas hq.known hq.mass
  intro n v
  simp only [base,Cap.data,map_add,inner_add_right]
  have hm := (discount η).continuous.measurable.comp
    (init_measurable.comp (hξ.mono (F.mono (show 0 ≤ Past.cutoff n v from bot_le)) le_rfl))
  exact ((innerSL ℝ (Past.test n v)).continuous.measurable.comp hm).add (h n v)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem mem_data (η : ℝ≥0) (hξ : Measurable[F 0] ξ) (hq : Cap.Density P F q)
    (hx : MemLp (fun ω => ((ξ ω).mass : ℝ)) 2 P)
    (hs : MemLp (fun ω => ∫ y, q ω y ∂slab) 2 P) :
    MemLp (base η (Cap.data ξ q)) 2 P := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd 1
  have hi : MemLp (fun ω => Conv.init 1 (ξ ω)) 2 P := by
    refine (hx.const_mul C).of_le
      (init_measurable.comp (hξ.mono (F.le 0) le_rfl)).aestronglyMeasurable ?_
    filter_upwards with ω
    apply le_trans _ (Real.le_norm_self _)
    have h := norm_integral_le_of_norm_le_const (μ := (ξ ω).toMeasure) (f := Conv.atom 1 0)
      (ae_of_all _ (hC 0))
    simpa only [Conv.init,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] using h
  have hj : MemLp (fun ω => mix slab id (q ω)) 2 P := by
    refine (hs.const_mul C).of_le (mix_meas hq.meas).aestronglyMeasurable ?_
    filter_upwards [hq.mass,hq.nonneg] with ω hω hp
    apply le_trans _ (Real.le_norm_self _)
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hω.const_mul C)
    filter_upwards [hp] with z hz
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ _) hz
  exact (discount η).comp_memLp' (hi.add hj)

include e in
theorem density [Countable κ] (d : HilbertBasis κ ℝ Conv.Space) (D : MarkedPRM a P F)
    (r : Params P F a M B R c S η δ) (hξ : Measurable[F 0] ξ) (hq : Cap.Density P F q)
    (hx : MemLp (fun ω => ((ξ ω).mass : ℝ)) 2 P)
    (hs : MemLp (fun ω => ∫ y, q ω y ∂slab) 2 P) :
    ∃ H L, Solution d D M S c (Cap.data ξ q) H L ∧ energy P η H ≠ ∞ :=
  construct e d D r (known_data η hξ hq) (mem_data η hξ hq hx hs)

theorem band_positive [Countable κ] (r : Params P F a M B R c S η δ)
    (hξ : Measurable[F 0] ξ) (hq : Cap.Density P F q)
    {ε : ℝ} (hp : 0 < ε) (hl : ε < M)
    (h : Solution d D M (Ioc ε M) c (Cap.data ξ q) H L) : Positive P (view H) :=
  Cap.density_positive (k := ⟨ε,M,hp,hl⟩) r.nonneg r.radius r.coeff r.support
    (pred_view r.pred) hξ hq h.pred h.mem h.jump h.mild

end Unified.Local20.Single
