import Joint14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable {b δ L : ℝ} (hl : 0 ≤ L)
local notation "Π₁" => Panel P a b δ L
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

omit ha hl in
theorem derivative_L1 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (d : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (h : ∃ C : ℝ, ∀ x ∈ Icc a b, |g x| ≤ C) :
    IntervalIntegrable g volume a b := by
  obtain ⟨C,hc⟩ := h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have ax := ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))
  have mg : AEStronglyMeasurable g (cut a b) :=
    (stronglyMeasurable_deriv f).aestronglyMeasurable.congr
      (ax.mono fun x hx => (d x ⟨hx.1.le,hx.2⟩).deriv)
  refine (integrable_const C).mono' mg ?_
  filter_upwards [ax] with x hx
  rw [Real.norm_eq_abs]
  exact hc x ⟨hx.1.le,hx.2⟩

omit hl in
theorem h_interval (hz : Good D ρ z) (hab : a ≤ b) (x : ℝ) :
    IntervalIntegrable (fun r => hPsi P D ha A ρ (z,x,r)) volume a b := by
  apply derivative_L1 (f:=fun r => valPsi P D ha A (z,x,r)) hab
    (fun r hr => scale_at P ha A hz (ha.trans_le hr.1) x)
  by_cases ne : D.m z = 0
  · refine ⟨0,fun r hr => ?_⟩
    have null : ((win P D ha).now (z,x,r)).z = 0 := by
      change (∫ y, P.weight (posH a r) x y ∂D.m z) = 0
      simp [ne]
    simp [hPsi,null]
  have c : ContinuousOn (P.q1 (ρ z) x) (Icc a b) :=
    fun r hr => (P.differentiate (ha.trans_le hr.1) hz.2 x).heat1.continuousAt.continuousWithinAt
  obtain ⟨h,hh,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) c
  have hl : 0 ≤ (ac (ρ z)).real univ := measureReal_nonneg
  have hp := pos_q P hz ne (ha.trans_le hh.1) x
  obtain ⟨B,_,bound⟩ := (derivative_est P ha A (b:=b) hl hp).1
  refine ⟨B,fun r hr => ?_⟩
  rw [hPsi,obs_q P ha hz,posH_eq b ha hr,if_neg (pos_q P hz ne (ha.trans_le hr.1) x).ne']
  simp only [atH,posH_eq b ha hr]
  exact bound ⟨ρ z,x,r,hr,hz.2,le_rfl,m hr⟩

omit hl in
theorem x_interval (hz : Good D ρ z) {R : ℝ} (hR : 0 ≤ R) (h : ℝ) :
    IntervalIntegrable (fun x => xxH P D ha A ρ (z,x,h)) volume (-R) R := by
  have lr := neg_le_self hR
  apply derivative_L1 (f:=fun x => xH P ha A D (z,x,h)) lr
    (fun x _ => (space_at P ha A hz h x).2)
  by_cases ne : D.m z = 0
  · refine ⟨0,fun x _ => ?_⟩
    have null : ((win P D ha).now (z,x,h)).z = 0 := by
      change (∫ y, P.weight (posH a h) x y ∂D.m z) = 0
      simp [ne]
    simp [xxH,null]
  have ph := posH_pos ha h
  have c : ContinuousOn (fun x => P.q1 (ρ z) x (posH a h)) (Icc (-R) R) :=
    fun x _ => ((P.differentiate ph hz.2 x).space x).continuousAt.continuousWithinAt
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr) c
  have hl : 0 ≤ (ac (ρ z)).real univ := measureReal_nonneg
  have hp := pos_q P hz ne ph x
  obtain ⟨B,_,bound⟩ := (derivative_est P ph A (b:=posH a h) hl hp).2
  refine ⟨B,fun y hy => ?_⟩
  rw [xxH,obs_q P ha hz,if_neg (pos_q P hz ne ph y).ne']
  exact bound ⟨ρ z,y,posH a h,⟨le_rfl,le_rfl⟩,hz.2,le_rfl,m hy⟩
