import Unified.Local16.Capture

/-! Lower bound by the squared jumps of a simple random measure. -/
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem capture_all {N : Measure Point} [SigmaFinite N] (hu : ∀ᵐ p ∂N, N {p} = 1)
    (hs : ∀ r : ℝ≥0, 0 < r → N {p : Point | p.1 = r} ≤ 1)
    {L : ℝ≥0 → ℝ} (hc : IsCadlag L) (s t : ℝ≥0) :
    (∫⁻ p in {p : Point | p.1 ∈ Ioc s t},
      ENNReal.ofReal ((L p.1 - Function.leftLim L p.1)^2) ∂N) ≤
      liminf (meshSum L s t) atTop := by
  let S := {p : Point | p.1 ∈ Ioc s t ∧ N {p} = 1}
  have hS : S.Countable := by
    refine (Measure.countable_meas_level_set_pos (μ := N) (g := id) measurable_id).mono ?_
    intro p hp
    change 0 < N {p}
    rw [hp.2]
    exact zero_lt_one
  have he : {p : Point | p.1 ∈ Ioc s t} =ᵐ[N] S := by
    filter_upwards [hu] with p hp
    simp [S,hp]
  let θ := fun p : S => p.val.1
  have hi : Function.Injective θ := by
    intro p q h
    apply Subtype.ext
    by_contra hn
    have hsub : ({p.val} : Set Point) ∪ {q.val} ⊆ {x : Point | x.1 = p.val.1} :=
      union_subset (singleton_subset_iff.mpr rfl) (singleton_subset_iff.mpr h.symm)
    have hle := (measure_mono hsub).trans
      (hs _ ((show 0 ≤ s from bot_le).trans_lt p.property.1.1))
    rw [measure_union (disjoint_singleton.mpr hn) (measurableSet_singleton _),
      p.property.2,q.property.2] at hle
    norm_num at hle
  rw [Measure.restrict_congr_set he,lintegral_countable _ hS,tsum_eq_iSup_sum]
  refine iSup_le fun I => ?_
  simpa only [show ∀ p : S, N {p.val} = 1 from fun p => p.property.2,mul_one] using
    capture_finite I hi (fun p => p.property.1) hc

end Unified.Local16
