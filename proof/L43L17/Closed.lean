import L43L17.Elapsed
import Unified.Theory07.SwitchBoundary
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Theory07.Killing Unified.DotTakeover.L44 SHEUnified.R2
namespace DS5.RealRows.Same43
set_option maxHeartbeats 2400000
universe u
variable {Ω : Type u} {K q : ℝ} {j i : ℕ} {t r : ℝ≥0} {p : Origin Ω K q j} {y : ℝ}

def sealed (p : Origin Ω K q j) : Set (ℝ≥0 × ℝ) :=
  {z | ∀ i ∈ Finset.Icc 1 j, z.1 ∈ closedStage j i ((2-p.t : ℝ≥0) : ℝ) →
    |z.2-p.x| < radius K q i}

theorem elapsed_iff :
    (t,y) ∈ elapsed p ↔
      ∀ i ∈ Finset.Icc 1 j, t ∈ stage j i ((2-p.t : ℝ≥0) : ℝ) → |y-p.x| < radius K q i := by
  simp only [elapsed,mem_ofPred_eq,Origin.ball,window,add_tsub_cancel_left]

theorem sealed_sub (p : Origin Ω K q j) : sealed p ⊆ elapsed p := by
  rintro ⟨t,y⟩ hty
  exact elapsed_iff.mpr fun i hi ht => hty i hi (stage_subset_closed _ _ _ ht)

theorem sealed_zero (h : y ∈ p.ball p.t) : ((0:ℝ≥0),y) ∈ sealed p := by
  intro i hi ht
  apply h i hi
  rw [tsub_self]
  exact ⟨ht.1,ht.2.1,Or.inl (by simpa using switch_pos hi)⟩

theorem sealed_start [MeasurableSpace Ω] (p : Origin Ω K q j) (z : Ω) :
    ∀ᵐ x ∂(initial p z).toMeasure, ((0:ℝ≥0),x) ∈ sealed p := by
  unfold initial
  rw [FiniteMeasure.restrict_measure_eq]
  exact (ae_restrict_mem (p.borel ⟨le_rfl,p.time⟩)).mono fun _ h => sealed_zero h

noncomputable def edge (p : Origin Ω K q j) (i : ℕ) :=
  cut j ((2-p.t : ℝ≥0) : ℝ) i

theorem edge_le_turn (p : Origin Ω K q j) (hi : i ≤ j) :
    (edge p i : ℝ) ≤ v j i := by
  unfold edge cut
  rw [Real.coe_toNNReal _ (le_min (NNReal.coe_nonneg _) (v_nonneg hi))]
  exact min_le_right _ _

theorem edge_time (p : Origin Ω K q j) (hi : i ≤ j) : edge p i ≤ 2-p.t := by
  change (edge p i : ℝ) ≤ ((2-p.t:ℝ≥0) : ℝ)
  unfold edge cut
  rw [Real.coe_toNNReal _ (le_min (NNReal.coe_nonneg _) (v_nonneg hi))]
  exact min_le_left _ _

theorem edge_lt (p : Origin Ω K q j) (hi : i ≤ j) (he : edge p i < edge p (i-1)) :
    v j i ≤ ((2-p.t : ℝ≥0) : ℝ) := by
  by_contra! h
  have eq : edge p i = 2-p.t := by
    simp [edge,cut,min_eq_left h.le]
  exact he.not_ge ((edge_time p (Nat.le_trans (Nat.sub_le i 1) hi)).trans eq.symm.le)

theorem edge_open (p : Origin Ω K q j) (hq : 2 < q) (hi : i ∈ Finset.Icc 1 j)
    (he : edge p i < edge p (i-1)) (ht : t ∈ Ioc (edge p i) (edge p (i-1))) :
    (t,y) ∈ sealed p ↔ |y-p.x| < radius K q i := by
  have hit := (Finset.mem_Icc.mp hi).2
  have lv := edge_lt p hit he
  constructor
  · intro h
    exact h i hi (by rw [closed_eq hit lv]; exact ⟨ht.1.le,ht.2⟩)
  intro hy k hk hm
  have hki : k ≤ i := by
    by_contra! hbad
    have hm' : (t : ℝ) ≤ v j i :=
      hm.2.2.trans (v_anti j (show i ≤ k-1 by omega))
    have le : t ≤ edge p i := by
      change (t:ℝ) ≤ (edge p i:ℝ)
      rw [edge,cut,min_eq_right lv,Real.coe_toNNReal _ (v_nonneg hit)]
      exact hm'
    exact ht.1.not_ge le
  exact lt_of_lt_of_le hy (radius_anti p.hk hq hki)

end DS5.RealRows.Same43
