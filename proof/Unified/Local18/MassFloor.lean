import Unified.Local18.LowLimit
import Unified.Local18.HeatDeficit

/-! A random positive lower bound for total mass up to a surviving
horizon, including all the positive-time left limits. Only an *upper*
bound on the pairing by a multiple of mass is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}


open TopologicalSpace

omit m in
theorem deficit_le_mass (X : Paths.Process Ω) (T s : ℝ≥0) (ω : Ω) :
    deficit X T s ω ≤ (‖originProbe.f‖ + 1) * ((X s ω).mass : ℝ) := by
  let f := originProbe.flow ((T:ℝ)+1/2-s)
  let z := Gaussian.pair (X s ω) f.f
  have b : ∀ x, ‖f.f x‖ ≤ ‖originProbe.f‖ + 1 := fun x =>
    (Mild.heat_bound originProbe.f ((Real.sqrt ((T:ℝ)+1/2-s))^2) x).trans
      (le_add_of_nonneg_right zero_le_one)
  change 1 - Real.exp (-z) ≤ _
  refine le_trans (b := z) ?_ ((le_abs_self z).trans (Clock.pairing_bound b (X s ω)))
  linarith [Real.add_one_le_exp (-z)]

theorem floor_grid {Y : ℝ≥0 → ℝ} (hy : IsCadlag Y) {T : ℝ≥0} {c : ℝ}
    (hb : ∀ i, c ≤ Y (min (denseSeq ℝ≥0 i) T)) : ∀ t ≤ T, c ≤ Y t := by
  intro t ht
  rcases ht.eq_or_lt with rfl | h
  · obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioi
      (show (Ioi t).Nonempty from exists_gt t)
    simpa only [min_eq_right (show t < denseSeq ℝ≥0 i from hi).le] using hb i
  by_contra! bad
  obtain ⟨u,hu,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hy.isRightContinuous t).eventually (gt_mem_nhds bad))
  obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min hu h))
  have b := hb i
  rw [min_eq_left (lt_min_iff.mp hi.2).2.le] at b
  exact b.not_gt (sub ⟨hi.1,(lt_min_iff.mp hi.2).1⟩)

theorem left_floor {Y : ℝ≥0 → FM} (hy : IsCadlag Y) {c : ℝ} {T : ℝ≥0}
    (hb : ∀ t ≤ T, c ≤ ((Y t).mass : ℝ)) {t : ℝ≥0} (ht : 0 < t) (hle : t ≤ T) :
    c ≤ ((Function.leftLim Y t).mass : ℝ) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hc := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  refine ge_of_tendsto ((hc.tendsto _).comp (hy.tendsto_nhdsLT_leftLim t)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hb s ((show s < t from hs).le.trans hle)

variable [F.IsComplete P] [F.IsRightContinuous] {p : Parameters}

theorem survival_mass_floor {ξ : Ω → FM} {L : ℕ}
    (h : Evolution p P F ξ X u) (hl : Resolve.Bounded ξ P L) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, X T ω ≠ 0 → ∃ c : ℝ, 0 < c ∧
      (∀ t ≤ T, c ≤ ((X t ω).mass : ℝ)) ∧
      (∀ t ∈ Ioc 0 T, c ≤ ((Function.leftLim (fun s => X s ω) t).mass : ℝ)) := by
  let d := fun i => min (denseSeq ℝ≥0 i) T
  have ad := h.paths.adapted
  have law := low_limit (deficit_ad ad T) (deficit_int ad T) (deficit_cost h hl T)
    d (fun _ => min_le_right ..) (deficit_nonneg X T T)
  filter_upwards [h.paths.cadlag,law] with ω hy hw alive
  have hn := mt hw (mt (deficit_zero_iff X T ω).mp alive)
  push Not at hn
  obtain ⟨ε,he,hb⟩ := hn
  have hp : 0 < ‖originProbe.f‖ + 1 := by positivity
  let c := ε / (‖originProbe.f‖ + 1)
  have b : ∀ t ≤ T, c ≤ ((X t ω).mass : ℝ) := by
    refine floor_grid (hy.continuous_comp
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)) ?_
    intro i
    exact (div_le_iff₀' hp).mpr ((hb i).trans (deficit_le_mass X T (d i) ω))
  exact ⟨c,div_pos he hp,b,fun _ ht => left_floor hy b ht.1 ht.2⟩

end Unified.Local18
