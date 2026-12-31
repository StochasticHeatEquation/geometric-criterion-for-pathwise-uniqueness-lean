import DotBias6.Weak04
import Unified.Local16.WeakCutTransfer
import Unified.BridgeRestart

/-! Stable driver. Both solutions use the same marked point process,
including its mark truncations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Local17.ShortRestart Unified.Couple Unified.Stable
open Unified.Conv
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SHEUnified.Group11.WeakCutActual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {a q γ B ξ : ℝ} {K : ℝ≥0∞}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {A : Set ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M N : ℝ≥0 → Ω → Conv.Space}
    {α : Stable.Index}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM α P F}

theorem jump_restart (hm : MeasurableSet A)
    (hn : ∀ (y : ℝ) (x : ℝ≥0), 0 ≤ shifted A ξ γ y x)
    (h : L28Jump D (shifted A ξ γ) μ X u) (r T : ℝ≥0) :
    ∃ M, Tail.Jump basis D (Conv.integrand T 1 (amp (shifted A ξ γ) u)) r T univ M ∧
      ∀ᵐ ω ∂P, Local17.Short.Restarted r T X u M ω := by
  have hb := shifted_measurable hm ξ γ
  have p := integrand_pred (amp_pred hb h.paths.predictable) T 1
  have f := clock_tail (h.conv_clock hb hn T) r
  obtain ⟨M,j⟩ := Tail.jump_exists basis D p MeasurableSet.univ f
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  refine ⟨M,j,identify_space ((Unified.Conv.RootPath.field_integrable h.paths).mono fun _ hw => hw T) ?_⟩
  intro G
  obtain ⟨hg,he⟩ := duality op h.paths.cadlag h.paths.initial (Mild.weak_cut_current_pair h.paths T) G r
  obtain ⟨I,hi,hi'⟩ := hJ _ hg
  have hM := j.scalarize p MeasurableSet.univ f (Conv.test G)
  rw [jump_scalar] at hM
  filter_upwards [he,hi',hi.unique hM] with ω hw hv hu
  rw [hw,hv,hu T,inner_add_right,initial_pair]

theorem jump_sub
    (hn : ∀ (y : ℝ) (x : ℝ≥0), 0 ≤ shifted A ξ γ y x)
    (hx : Tail.Jump basis D (Conv.integrand T 1 (amp (shifted A ξ γ) u)) r T univ M)
    (hy : Tail.Jump basis D (Conv.integrand T 1 (amp (shifted A ξ γ) v)) r T univ N) :
    Tail.Jump basis D (Pair.heat T (H A ξ γ u v)) r T univ (fun s ω => M s ω - N s ω) := by
  refine ⟨fun s => (hx.1 s).sub (hy.1 s),fun ω => (hx.2.1 ω).sub (hy.2.1 ω),fun i => ?_⟩
  have h := (hx.2.2 i).sub (hy.2.2 i)
  convert h using 1
  · funext z
    simp only [markedSlice,Pi.sub_apply,Tail.component,heat_sub hn,inner_sub_right]
    by_cases hz : z.2 ∈ (univ : Set Stable.Point) ∩ Prod.fst ⁻¹' Ioc r T
    · rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem hz,sub_mul]
    rw [indicator_of_notMem hz,indicator_of_notMem hz,indicator_of_notMem hz,sub_self]
  funext s ω
  simp only [Pi.sub_apply,inner_sub_right]

theorem jump_mass (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) (r T : ℝ≥0) :
    ∃ J, Compensated D (markedSlice (fun ω s y => H A ξ γ u v s ω y) r T univ) J ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc r T,
        J t ω = massDifference X Y ω t - massDifference X Y ω r := by
  let g := gapMark A ξ γ u v
  let I := gapNoise X Y μ ν
  have hi := (gap_equation_l28 hA hx hy).after r
  let f := (futureSet r univ).indicator g
  have he : f - (futureSet T univ).indicator f =
      markedSlice (fun ω s y => H A ξ γ u v s ω y) r T univ := by
    funext z
    have e : T < z.2.1 ↔ ¬ z.2.1 ≤ T := not_le.symm
    by_cases h : r < z.2.1 <;> by_cases h' : z.2.1 ≤ T <;>
      simp [f,g,gapMark,H,futureSet,markedSlice,indicator,h,h',e]
  let R := fun t ω => I t ω - I (min r t) ω
  refine ⟨fun t ω => R t ω - (R t ω - R (min T t) ω),?_,?_⟩
  · rw [← he]
    exact hi.sub (hi.after T)
  filter_upwards with ω t ht
  simp only [min_eq_right ht.2,min_eq_left ht.1,R,I,gapNoise]
  ring

theorem jump (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hq : 1 < q) (hqa : q < α.val)
    (hr : r ≤ 2) (hA : Bornology.IsBounded A) (hm : MeasurableSet A) (hξ : 0 < ξ)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (B : ℝ) (_hB : 1 ≤ B) :
    let L := bound α.val γ q B (Pair.jumpK α q)
    L ≠ ∞ ∧ ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) ω ≤ L := by
  have ha := zero_lt_one.trans α.property.1
  have hn := positive A hξ ((one_div_pos.mpr ha).le.trans hg) hg'.le
  have p := pred hm hx.paths.predictable hy.paths.predictable ξ γ
  have hf : ∀ᵐ ω ∂P, Tail.clock α.val r 2 (H A ξ γ u v) ω ≠ ∞ := by
    filter_upwards [gap_clock_l28 hA hx hy] with ω hw
    rw [← amplitudeClock_eq]
    exact ne_top_of_le_ne_top (hw 2).ne (lintegral_mono_set (Ioc_subset_Ioc bot_le le_rfl))
  obtain ⟨M,hM,em⟩ := jump_restart hm hn hx r 2
  obtain ⟨N,hN,en⟩ := jump_restart hm hn hy r 2
  obtain ⟨J,hJ,ej⟩ := jump_mass hA hx hy r 2
  have hK : Pair.jumpK α q ≠ ∞ := ENNReal.ofReal_ne_top
  exact ⟨bound_ne α.property.1 α.property.2.le hg hg' (zero_lt_one.trans hq) B hK,
    transfer α.property.1 α.property.2.le hg hg' hq hK hr hξ hx.paths hy.paths ho hf ej em en
      (Pair.jump_maximal hq.le hqa p hf hJ (jump_sub hn hM hN)) B⟩

end SHEUnified.Group11.WeakCutActual
