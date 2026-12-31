import L43L17.Return
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


variable {l t : ℝ≥0} {f : ℝ≥0 × ℝ → ℝ}
    {G : ℝ≥0 → Ω → ℝ → ℝ} [F.IsRightContinuous]

open TopologicalSpace

omit m in
theorem right_shift {g : ℝ≥0 → ℝ} (hg : IsCadlag g) :
    IsRightContinuousOn (fun r => g (r-l)) (Icc l v) := by
  intro r hr
  have h : Continuous (fun s : ℝ≥0 => s-l) := by fun_prop
  exact (hg.isRightContinuous (r-l)).comp (f:=fun s : ℝ≥0 => s-l)
    (s:=Icc l v ∩ Ioi r) (x:=r) h.continuousWithinAt
    (fun _ hx => tsub_lt_tsub_right_of_le hr.1 hx.2)

omit m in
theorem right_equal {g f : ℝ≥0 → ℝ}
    (hg : IsRightContinuousOn g (Icc l v)) (hf : IsRightContinuousOn f (Icc l v))
    (eq : ∀ n, denseSeq ℝ≥0 n ∈ Icc l v → g (denseSeq ℝ≥0 n) = f (denseSeq ℝ≥0 n))
    (ev : g v = f v) (r : ℝ≥0) (hr : r ∈ Icc l v) : g r = f r := by
  rcases hr.2.eq_or_lt with e|e
  · rwa [e]
  have hset : Icc l v ∈ 𝓝[>] r := mem_of_superset (Ioo_mem_nhdsGT e)
    (fun _ hx => ⟨hr.1.trans hx.1.le,hx.2.le⟩)
  have ht : 𝓝[Icc l v ∩ Ioi r] r = 𝓝[>] r := by
    rw [nhdsWithin_inter,inf_comm]
    exact inf_eq_left.mpr (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hset))
  have h₁ := (hg r hr).tendsto
  have h₂ := (hf r hr).tendsto
  rw [ht] at h₁ h₂
  by_contra bad
  have ne : ∀ᶠ s in 𝓝[>] r, g s ≠ f s := by
    rcases lt_or_gt_of_ne bad with h|h
    · exact (h₁.eventually_lt h₂ h).mono fun _ hs => hs.ne
    · exact (h₂.eventually_lt h₁ h).mono fun _ hs => hs.ne'
  obtain ⟨s,hs,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ne.and hset)
  obtain ⟨_,⟨n,rfl⟩,hx⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show r < s from hs)
  exact (h hx).1 (eq _ (h hx).2)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem right_versions {V U : ℝ≥0 → Ω → ℝ} (hl : l ≤ v)
    (hV : ∀ᵐ z ∂P, IsRightContinuousOn (fun r => V r z) (Icc l v))
    (hU : ∀ᵐ z ∂P, IsRightContinuousOn (fun r => U r z) (Icc l v))
    (eq : ∀ r ∈ Icc l v, V r =ᵐ[P] U r) :
    ∀ᵐ z ∂P, ∀ r ∈ Icc l v, V r z = U r z := by
  have each (n : ℕ) :
      ∀ᵐ z ∂P, denseSeq ℝ≥0 n ∈ Icc l v → V (denseSeq ℝ≥0 n) z = U (denseSeq ℝ≥0 n) z := by
    by_cases h : denseSeq ℝ≥0 n ∈ Icc l v
    · exact (eq _ h).mono fun _ he _ => he
    · exact .of_forall fun _ k => (h k).elim
  filter_upwards [hV,hU,ae_all_iff.mpr each,eq v ⟨hl,le_rfl⟩] with z hv hu hz he
  exact right_equal hv hu hz he

variable {A : Calendar45}

omit [F.IsRightContinuous] in
theorem same_read
    (g : Scheduled (after F p.t) P (sealed p) steps (2-p.t) E B u b (initial p) X Y)
    (h : At45 P (after F p.t) R (sealed p) (2-p.t) d u (initial p) X A (v-p.t) I)
    (hv : v ∈ Icc p.t 2)
    {V : ℝ≥0 → Ω → ℝ}
    (eq : ∀ r ∈ Icc p.t v, V r =ᵐ[P] (roll p X).test v r)
    (rc : ∀ᵐ z ∂P, IsRightContinuousOn (fun r => V r z) (Icc p.t v)) :
    ∀ᵐ z ∂P, ∀ r ∈ Icc p.t v,
      V r z = plus45 (initial p) (A.weight (v-p.t)) I (r-p.t) z :=
  right_versions (U:=fun r => plus45 (initial p) (A.weight (v-p.t)) I (r-p.t)) hv.1 rc
    (h.law.cadlag.mono fun _ hz => right_shift hz)
    (fun r hr => ((eq r hr).trans (read_test g hv hr)).trans
      (h.survival _ (tsub_le_tsub_right hr.2 _)).symm)

end DS5.RealRows.Same43
