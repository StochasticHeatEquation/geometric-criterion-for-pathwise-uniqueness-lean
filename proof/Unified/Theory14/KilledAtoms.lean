import Unified.Theory14.KilledProfile

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


open Unified.Theory14.Candidates

variable {D : Finset ℤ} (L : Model D)

open Unified.Theory14.Source
variable {Ω : Type} {T : ℝ≥0} {N : ℤ → Ω → Measure Raw} {ω : Ω}
variable (R : ℝ) {f : Profile}

/-- The bound is needed for every possible mark, not just atoms. -/
theorem pre_bound (hf : Nonneg D f) (hR : 0 ≤ R) (i : ℤ) (hi : i ∈ D)
    (N : ℤ → Ω → Measure Raw) (T : ℝ≥0) (z : ℝ≥0 × Ω) :
    Events.threshold L (stop (drift L) R T N f) (pre (drift L) R T N f) i z ≤ cap L R := by
  let G := drift L
  let w := records L T N R z.2
  let a := run G R (initial f) (prior z.1 w)
  unfold Events.threshold
  split
  · next h =>
      have hb : mass L a.2 < R := prior_safe G R f
        (ordered_book L T (positive N) (cap L R) z.2) h.1 h.2
      have hp : Nonneg D a.2 := run_pos G R (a := initial f) hf _
      change L.l * L.e i * (value G R z.1 a i) ^ L.α ≤ _
      rw [value,ite_eq_left hb]
      exact rate_bound L (G.pos _ _ hp) ((G.contract _ _ hp).trans hb.le) i hi
  · rw [Pi.zero_apply,Real.zero_rpow (zero_lt_one.trans L.hα).ne',mul_zero]
    exact mul_nonneg L.hl.le (Real.rpow_nonneg (div_nonneg hR L.hl.le) _)

/-- Pathwise evaluation on a deterministic enclosing box. The integrand
can use the path itself. No independence of the thinned process is used. -/
theorem atom_sum (h : Good L T (positive N) ω) (i : ℤ) (hi : i ∈ D)
    (q : ℝ≥0 × Ω → ℝ) {b : ℝ} (hb : ∀ z, q z ≤ b) :
    ∃ A : Finset Raw, (∀ p, p ∈ A ↔ 1 ≤ N i ω {p} ∧ 0 < p.2.2 ∧ p.2.2 ≤ q (p.1,ω)) ∧
      (Events.rawJump (N i) q ω).toReal / L.l = ∑ p ∈ A, p.2.1 / L.l := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt b
  let μ := positive N i ω
  let v := Events.read μ (Events.box n)
  have hv : Events.Records μ (Events.box n) v := h.2.2 ⟨i,hi⟩ n
  let B (p : Raw) := 0 < p.2.2 ∧ p.2.2 ≤ q (p.1,ω)
  let g (p : Raw) := if B p then ENNReal.ofReal p.2.1 else 0
  have sub (p : Raw) (hp : B p) : p ∈ Events.box n := ⟨hp.1,hp.2.trans ((hb _).trans hn.le)⟩
  refine ⟨v.toFinset.filter B,?_,?_⟩
  · intro p
    rw [Finset.mem_filter,List.mem_toFinset,hv.mem]
    constructor
    · rintro ⟨⟨_,ha⟩,hp⟩
      exact ⟨by rwa [← singleton_eq hp.1],hp⟩
    · rintro ⟨ha,hp⟩
      exact ⟨⟨sub p hp,by change 1 ≤ positive N i ω {p}; rwa [singleton_eq hp.1]⟩,hp⟩
  · rw [← same_jump N i ω q]
    have he : Events.rawJump (positive N i) q ω = ∫⁻ p in Events.box n, g p ∂μ := by
      rw [← lintegral_indicator (Events.box_meas n)]
      apply lintegral_congr
      intro p
      change g p = _
      by_cases hp : p ∈ Events.box n
      · exact (indicator_of_mem hp g).symm
      · simp [indicator_of_notMem hp,g,mt (sub p) hp]
    rw [he,hv.lintegral,← List.sum_toFinset g hv.ordered.nodup,
      ENNReal.toReal_sum (fun p _ => by split <;> simp),
      ← Finset.sum_div,Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hz := (h.1 (⟨i,hi⟩,p) ((hv.mem p).mp (List.mem_toFinset.mp hp)).2).2
    have h0 : 0 ≤ p.2.1 := L.hε.le.trans hz
    by_cases hq : 0 < p.2.2 ∧ p.2.2 ≤ q (p.1,ω) <;>
      simp [B,hq,ENNReal.toReal_ofReal h0]
end Unified.Theory14.Killed
