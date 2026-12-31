import Unified.DotTakeover.G04StopR9

open MeasureTheory Set Filter Unified Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Iterate.Data
open Progress Recovery Weights SourceR2

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} (D : MarkedPRM j P F) (b : Data)
    {ω : Ω} {t : ℝ≥0} {n : ℕ}

def state (D : MarkedPRM j P F) (n : ℕ) (t : ℝ≥0) (ω : Ω) :=
  finite (Paths.densityMeasure (b.stageField D n t ω))

def pathAt (D : MarkedPRM j P F) : ℕ → Paths.Process Ω
  | 0 => fun t ω => if t = 0 then b.μ else b.state D 0 t ω
  | n+1 => fun t ω =>
    if b.arrival D n ω ≤ (t:WithTop ℝ≥0) then
      if b.arrival D n ω = ↑t ∨ b.L ≤ mass (b.postState D n ω)
      then b.postState D n ω else b.state D (n+1) t ω
    else pathAt D n t ω

def path (D : MarkedPRM j P F) : Paths.Process Ω :=
  fun t ω => b.pathAt D (b.halt D ω) t ω

theorem arrival_pos (n : ℕ) (ω : Ω) : (0:WithTop ℝ≥0) < b.arrival D n ω := by
  rw [arrival,next_eq]
  cases he : b.choice D n ω with
  | none => exact WithTop.coe_lt_top _
  | some p => exact WithTop.coe_lt_coe.mpr ((b.chosen D he).1.1.1.1.1)

theorem pathAt_zero (n : ℕ) (ω : Ω) : b.pathAt D n 0 ω = b.μ := by
  induction n with
  | zero => simp [pathAt]
  | succ n ih =>
    simp only [pathAt,WithTop.coe_zero,ite_eq_right (b.arrival_pos D n ω).not_ge,ih]

theorem path_zero (ω : Ω) : b.path D 0 ω = b.μ := b.pathAt_zero D _ _

theorem path_stable (he : b.choice D n ω = none) (k : ℕ) (hk : n ≤ k)
    (t : ℝ≥0) : b.pathAt D k t ω = b.pathAt D n t ω := by
  induction k,hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hx : b.arrival D k ω = ⊤ := by rw [arrival,next_eq,(b.stable_none D he k hk).1]; rfl
    simp only [pathAt,hx,ite_eq_right (WithTop.coe_lt_top t).not_ge,ih]

variable [F.IsRightContinuous] [F.IsComplete P]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem at_time {v : Paths.Field Ω} (hv : Paths.PredictableField F.predictable v) (t : ℝ≥0) :
    Measurable[F t] (fun ω => finite (Paths.densityMeasure (v t ω))) := by
  intro S hS
  have hm := density_meas hv (finite_meas hS)
  have hp := measurable_inclusion_predictable (𝓕:=F) (i:=t) hm
  let : MeasurableSpace Ω := F t
  let f : Ω → Iic t × Ω := fun ω => (⟨t,le_refl t⟩,ω)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  exact hf hp

theorem state_meas (hb : b.good) (n : ℕ) (t : ℝ≥0) :
    Measurable[F t] (b.state D n t) :=
  at_time (b.valid_run D hb n).2 t

def observed (D : MarkedPRM j P F) (n : ℕ) (t : ℝ≥0) (ω : Ω) :=
  if b.arrival D n ω ≤ (t:WithTop ℝ≥0) then b.postState D n ω else (0:Space)

theorem observed_meas (hb : b.good) (n : ℕ) (t : ℝ≥0) :
    Measurable[F t] (b.observed D n t) := by
  intro A hA
  have eq : b.observed D n t ⁻¹' A =
      ((b.postState D n ⁻¹' A) ∩ {ω | b.arrival D n ω ≤ t}) ∪
      ({ω | b.arrival D n ω ≤ t}ᶜ ∩ {_ω : Ω | (0:Space) ∈ A}) := by
    ext ω
    simp only [observed,mem_preimage,mem_inter_iff,mem_union,mem_ofPred_eq,mem_compl_iff]
    split_ifs <;> tauto
  rw [eq]
  exact ((b.post_state_meas D hb n hA).2 t).union
    (((b.arrival_stop D hb n) t).compl.inter (MeasurableSet.const _))

theorem pathAt_adapted (hb : b.good) (n : ℕ) : Adapted F (b.pathAt D n) := by
  induction n with
  | zero =>
    intro t
    by_cases h : t = 0
    · simp only [pathAt,ite_eq_left h]; exact measurable_const
    simp only [pathAt,ite_eq_right h]; exact b.state_meas D hb 0 t
  | succ n ih =>
    intro t
    let Z := b.observed D n t
    have hm : Measurable[F t] Z := b.observed_meas D hb n t
    have eq : b.pathAt D (n+1) t = fun ω =>
        if b.arrival D n ω ≤ (t:WithTop ℝ≥0) then
          if b.arrival D n ω = ↑t ∨ b.L ≤ mass (Z ω) then Z ω else b.state D (n+1) t ω
        else b.pathAt D n t ω := by
      funext ω
      simp only [pathAt,Z,observed]
      split_ifs <;> rfl
    rw [eq]
    exact Measurable.ite (b.arrival_stop D hb n t)
      (Measurable.ite (((b.arrival_stop D hb n).measurableSet_eq t).union
        (measurableSet_le measurable_const (mass_meas.comp hm))) hm (b.state_meas D hb _ t)) (ih t)

theorem path_adapted (hb : b.good) : Adapted F (b.path D) := by
  intro t S hS
  have hm : MeasurableSet[F t]
      (⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), b.pathAt D n t ⁻¹' S) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => b.pathAt_adapted D hb n t hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) hm
  filter_upwards [b.exits D hb] with ω he
  have h := b.path_stable D (b.halt_spec D he).1
  simp only [mem_preimage,path,mem_iUnion,mem_iInter]
  constructor
  · exact fun hs => ⟨_,fun n hn => by rwa [h n hn]⟩
  rintro ⟨k,hk⟩
  simpa only [h _ (le_max_right k (b.halt D ω)) t] using
    hk (max k (b.halt D ω)) (le_max_left _ _)

end G04.Dual.Iterate.Data
