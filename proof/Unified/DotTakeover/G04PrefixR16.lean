import Unified.DotTakeover.G04FutureR15
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Iterate.Data
open Progress Recovery Weights SourceR2 ArcTest

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} (D : MarkedPRM j P F) (b : Data)
    {ω : Ω} {r s t : ℝ≥0} {n k : ℕ} {p : Point} {c : ℝ} {μ : Space}

theorem arr (hp : b.choice D n ω = some p) :
    b.arrival D n ω = ↑p.1 := by rw [arrival,next_eq,hp]; rfl

theorem arr_none (hp : b.choice D n ω = none) :
    b.arrival D n ω = ⊤ := by rw [arrival,next_eq,hp]; rfl

theorem arr_mono (ω : Ω) : Monotone (fun n => b.arrival D n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  cases h : b.choice D (n+1) ω with
  | none => rw [arr_none D b h]; exact le_top
  | some p =>
    rw [arr D b h]
    exact (show b.arrival D n ω < (p.1:WithTop ℝ≥0) from (b.chosen D h).1.1.2).le

theorem later_field (hn : n ≤ k) (ht : (t:WithTop ℝ≥0) ≤ b.arrival D n ω) (y : ℝ) :
    b.stageField D k t ω y = b.stageField D n t ω y := by
  induction k,hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hle : ¬ (b.run D (k+1)).r ω < (t:WithTop ℝ≥0) :=
      not_lt.mpr (ht.trans (b.arr_mono D ω hk))
    exact Eq.trans (ite_eq_right hle) ih

theorem later_path (hn : n ≤ k) (ht : (t:WithTop ℝ≥0) < b.arrival D n ω) :
    b.pathAt D k t ω = b.pathAt D n t ω := by
  induction k,hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have he : ¬ b.arrival D k ω ≤ (t:WithTop ℝ≥0) := (ht.trans_le (b.arr_mono D ω hk)).not_ge
    simp only [pathAt,ite_eq_right he,ih]

theorem before_next (ht : (t:WithTop ℝ≥0) ≤ b.arrival D n ω) (y : ℝ) :
    b.limitField D t ω y = b.stageField D n t ω y := by
  unfold limitField
  exact (liminf_congr ((eventually_ge_atTop n).mono fun _ hk => b.later_field D hk ht y)).trans
    (liminf_const _)

theorem after_eq (hp : b.choice D n ω = some p) (ht : p.1 < t) (y : ℝ) :
    b.stageField D (n+1) t ω y =
      if mass (b.postState D n ω) < b.L then
        (b.W (b.postState D n ω) ((t:ℝ) - p.1) y).toNNReal else 0 := by
  have hl : b.arrival D n ω < (t:WithTop ℝ≥0) := by
    rw [arr D b hp]; exact WithTop.coe_lt_coe.mpr ht
  rw [stage_after D b hl,arr D b hp,WithTop.untopD_coe]

theorem stage_finite (hw : GlobalLaw b.α c b.W) (ha : 0 < b.α) (ω : Ω) (n : ℕ) :
    ClockRoot.accrued b.α (b.stageField D n) ω b.T < ∞ := by
  induction n with
  | zero =>
    rw [← fuel_eq ha.le]
    apply fuel_fin (μ:=b.μ) hw
    intro t _ y
    simp only [NNReal.coe_zero, sub_zero]
    rfl
  | succ n ih =>
    cases hp : b.choice D n ω with
    | none =>
      rw [clock_eq (v:=b.stageField D (n+1)) (u:=b.stageField D n) (t:=b.T)
        (fun t _ _ y => b.later_field D (Nat.le_succ n) (by rw [arr_none D b hp]; exact le_top) y)
        le_rfl]
      exact ih
    | some p =>
      have ht : p.1 ≤ b.T := (b.chosen D hp).1.1.1.1.2.trans (min_le_left _ _)
      rw [← fuel_eq ha.le,slab_split (show (0:ℝ≥0) ≤ p.1 from bot_le) ht]
      apply (measure_union_le _ _).trans_lt
      apply ENNReal.add_lt_top.mpr
      constructor
      · rw [fuel_eq ha.le,← clock_eq (b.frozen D hp) (le_refl p.1)]
        exact (ClockRoot.accrued_mono _ _ _ ht).trans_lt ih
      by_cases hm : mass (b.postState D n ω) < b.L
      · apply fuel_fin (μ:=b.postState D n ω) hw
        intro t ht y
        simp only [after_eq D b hp ht.1,ite_eq_left hm]
      rw [fuel,withDensity_apply _ (slab_meas _ _)]
      apply lt_of_eq_of_lt _ ENNReal.zero_lt_top
      rw [← lintegral_zero_fun (μ:=(volume.prod volume).restrict (slab p.1 b.T))]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (slab_meas p.1 b.T)] with q hq
      have h : p.1 < q.1.toNNReal := NNReal.coe_lt_coe.mp (by
        rw [Real.coe_toNNReal _ (p.1.coe_nonneg.trans hq.1.1.le)]; exact hq.1.1)
      simp [after_eq D b hp h,hm,Real.zero_rpow ha.ne']

theorem cap_same (hw : GlobalLaw b.α c b.W) (ha : 0 < b.α)
    (he : b.choice D (b.halt D ω) ω = none) :
    endTime b.T (cap b.T b.α (b.killed D) b.B) ω = endTime b.T (b.cut D) ω := by
  apply le_antisymm _ (b.cut_le D)
  have hf : ClockRoot.accrued b.α (b.limitField D) ω b.T ≠ ∞ := by
    rw [clock_eq (u:=b.stageField D (b.halt D ω)) (t:=b.T)
      (fun _ _ _ _ => b.limit_eq D he _ _) le_rfl]
    exact (b.stage_finite D hw ha ω _).ne
  have h := (before_iff (T:=b.T) (B:=b.B) (α:=b.α) (v:=b.killed D) (ω:=ω)).mp le_rfl
  by_contra! ht
  have hl := h.2 _ ht
  rw [clock_eq (b.through D) le_rfl,cut,cap_eq] at hl
  change ClockRoot.B b.T b.α (b.limitField D) (ENNReal.ofReal b.B) ω < ENNReal.ofReal b.B at hl
  rw [ClockRoot.B_min hf] at hl
  have hnot : ClockRoot.accrued b.α (b.limitField D) ω b.T < ENNReal.ofReal b.B := by
    exact lt_of_not_ge fun hle => hl.not_ge (le_min le_rfl hle)
  rw [cut,cap_eq,ClockRoot.hit,RootAux.first_top (ClockRoot.accrued_mono _ _ _) hnot] at ht
  exact ht.not_ge h.1

theorem through_stop (hw : GlobalLaw b.α c b.W) (ha : 0 < b.α)
    (he : b.choice D (b.halt D ω) ω = none) :
    SameTo (b.killed D) (b.limitField D) ω (endTime b.T (b.stop D) ω) := by
  have h := (b.end_iff (ω:=ω) (τ:=b.massTime D) (v:=b.killed D)).mp le_rfl
  exact fun t ht hle => b.through D t ht (hle.trans (h.1.trans_eq (b.cap_same D hw ha he)))

end G04.Dual.Iterate.Data
