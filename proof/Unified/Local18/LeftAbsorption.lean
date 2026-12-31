import Unified.Local18.MassFloor
import Unified.ResolveUniversal

/-! One exceptional set for all horizons. From a positive state one
can always move to a strictly later dense observation that is positive.
This also handles a jump exactly at the end of a window. -/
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

def MassSeparated (Y : ℝ≥0 → FM) : Prop :=
  ∀ T, Y T ≠ 0 → ∃ c : ℝ, 0 < c ∧
    (∀ t ≤ T, c ≤ ((Y t).mass : ℝ)) ∧
    (∀ t ∈ Ioc 0 T, c ≤ ((Function.leftLim Y t).mass : ℝ))

theorem positive_dense {Y : ℝ≥0 → FM} (hy : IsCadlag Y) {T : ℝ≥0} (h : Y T ≠ 0) :
    ∃ i, T < denseSeq ℝ≥0 i ∧ Y (denseSeq ℝ≥0 i) ≠ 0 := by
  have hp : 0 < ((Y T).mass : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero
    (mt (FiniteMeasure.mass_zero_iff _).mp h))
  have hc := hy.continuous_comp (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)
  obtain ⟨u,hu,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hc.isRightContinuous T).eventually (lt_mem_nhds hp))
  obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show T < u from hu))
  refine ⟨i,hi.1,fun hz => ?_⟩
  have b : 0 < ((Y (denseSeq ℝ≥0 i)).mass : ℝ) := sub hi
  simp [hz] at b

theorem mass_separated [F.IsComplete P] [F.IsRightContinuous] {p : Parameters}
    {ξ : Ω → FM} {L : ℕ}
    (h : Evolution p P F ξ X u) (hl : Resolve.Bounded ξ P L) :
    ∀ᵐ ω ∂P, MassSeparated (fun t => X t ω) := by
  filter_upwards [h.paths.cadlag,ae_all_iff.mpr
    (fun i => survival_mass_floor h hl (denseSeq ℝ≥0 i))] with ω hy hw T hT
  obtain ⟨i,hi,hp⟩ := positive_dense hy hT
  obtain ⟨c,hc,b,l⟩ := hw i hp
  exact ⟨c,hc,fun t ht => b t (ht.trans hi.le),fun t ht => l t ⟨ht.1,ht.2.trans hi.le⟩⟩

theorem absorbs_zero {Y : ℝ≥0 → FM} (h : MassSeparated Y) (t : ℝ≥0)
    (hz : Y t = 0 ∨ (0 < t ∧ Function.leftLim Y t = 0)) :
    ∀ s ≥ t, Y s = 0 := by
  intro s hs
  by_contra hn
  obtain ⟨c,hc,b,l⟩ := h s hn
  rcases hz with e | ⟨ht,e⟩
  · have hp := hc.trans_le (b t hs)
    simp [e] at hp
  have hp := hc.trans_le (l t ⟨ht,hs⟩)
  simp [e] at hp

variable [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ}
    {W : WhiteNoise P F} {b : Stable.Index} {D : Stable.MarkedPRM b P F}

theorem family_separated {ξ : Ω → FM} {p : Parameters} (h : Resolve.Family p P F ξ X u) :
    ∀ᵐ ω ∂P, MassSeparated (fun t => X t ω) := by
  let A := fun n : ℕ => {ω | ((ξ ω).mass : ℝ) ≤ n}
  have step (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ A n → MassSeparated (fun t => X t ω) := by
    have hm : MeasurableSet[F 0] (A n) :=
      measurableSet_le (Clock.measurable_mass.comp h.base.paths.initial_measurable) measurable_const
    by_cases hp : P (A n) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hp] with ω hw hn
      exact False.elim (hw hn)
    have hb : Resolve.Bounded (fun ω : A n => ξ ω.val) (conditioned hm hp) n :=
      ae_of_all _ fun ω => ω.property
    have he := mass_separated (h.condition hm hp) hb
    rw [ae_iff,conditioned_apply] at he
    rw [ae_iff]
    refine measure_mono_null ?_
      ((mul_eq_zero.mp he).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top P _)))
    intro ω hw
    have bad := not_imp.mp hw
    exact ⟨⟨ω,bad.1⟩,bad.2,rfl⟩
  filter_upwards [ae_all_iff.mpr step] with ω hw
  obtain ⟨n,hn⟩ := exists_nat_gt ((ξ ω).mass : ℝ)
  exact hw n hn.le

theorem white_start_left_absorbed {ξ : Ω → FM} (h : WhiteStart W γ ξ X u) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = 0 ∨ (0 < t ∧ Function.leftLim (fun r => X r ω) t = 0) →
      ∀ s ≥ t, X s ω = 0 :=
  (family_separated (white_family h)).mono fun _ hw => absorbs_zero hw

theorem jump_start_left_absorbed {ξ : Ω → FM} (h : JumpStart D γ ξ X u) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = 0 ∨ (0 < t ∧ Function.leftLim (fun r => X r ω) t = 0) →
      ∀ s ≥ t, X s ω = 0 :=
  (family_separated (jump_family h)).mono fun _ hw => absorbs_zero hw

theorem white_mass_separated (h : Gaussian.Solution W γ μ X u) :
    ∀ᵐ ω ∂P, MassSeparated (fun t => X t ω) :=
  family_separated (white_family (white_start_iff.mp h).2)

theorem jump_mass_separated (h : Stable.LocalSolution D γ μ X u) :
    ∀ᵐ ω ∂P, MassSeparated (fun t => X t ω) :=
  family_separated (jump_family (jump_start_iff.mp h).2)

theorem white_left_absorbed (h : Gaussian.Solution W γ μ X u) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = 0 ∨ (0 < t ∧ Function.leftLim (fun r => X r ω) t = 0) →
      ∀ s ≥ t, X s ω = 0 :=
  (white_mass_separated h).mono fun _ hw => absorbs_zero hw

theorem jump_left_absorbed (h : Stable.LocalSolution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = 0 ∨ (0 < t ∧ Function.leftLim (fun r => X r ω) t = 0) →
      ∀ s ≥ t, X s ω = 0 :=
  (jump_mass_separated h).mono fun _ hw => absorbs_zero hw

end Unified.Local18
