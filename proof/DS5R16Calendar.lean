import Unified.Theory07.Wiener
import FarSurvival

/-! The elapsed dyadic calendar on the physical interval [t,2].  Each
    switching point is assigned by the original half-open stages. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Theory07.Killing
open scoped NNReal ENNReal
namespace DS5.RealRows
set_option maxHeartbeats 2800000

variable {t r v : ℝ≥0} {x K q : ℝ} {J : ℕ}

def window (t : ℝ≥0) (x K q : ℝ) (J : ℕ) (u : ℝ≥0) : Set ℝ :=
  {y | ∀ i ∈ Finset.Icc 1 J, u-t ∈ stage J i ((2-t : ℝ≥0) : ℝ) →
     |y-x| < radius K q i}

theorem calendar_cell (small : s J ≤ 1/8) (start : (5:ℝ)/4 ≤ t)
    (hr : r ∈ Icc t 2) :
    ∃ i ∈ Finset.Icc 1 J, s i - s J ≤ (r:ℝ) - t ∧
      window t x K q J r = {y | |y-x| < K * s i ^ (1/q)} := by
  have hJ : 1 ≤ J := by
    by_contra! e
    have : J = 0 := by omega
    rw [this] at small
    norm_num [s] at small
  have dur : ((2-t : ℝ≥0) : ℝ) ≤ 1 - s J := by
    rw [NNReal.coe_sub (hr.1.trans hr.2)]
    norm_num
    linarith
  have h : (r-t) ∈ ⋃ i ∈ Finset.Icc 1 J, stage J i ((2-t : ℝ≥0) : ℝ) := by
    rw [stage_cover hJ dur]
    exact show r-t ≤ 2-t from tsub_le_tsub_right hr.2 t
  obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp h
  refine ⟨i,hi,?_,?_⟩
  · rw [← NNReal.coe_sub hr.1]
    exact ht.1
  ext y
  refine ⟨fun hy => hy i hi ht,?_⟩
  intro hy j hj ht'
  rw [stage_unique (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hi).1 ht' ht]
  exact hy

theorem calendar_step (small : s J ≤ 1/8) (start : (5:ℝ)/4 ≤ t)
    (r : ℝ≥0) (hr : r ∈ Icc t 2) :
    ∃ e : ℝ, 0 < e ∧ e - s J ≤ (r:ℝ)-t ∧
      window t x K q J r = {y | |y-x| < K * e ^ (1/q)} := by
  obtain ⟨i,_,le,eq⟩ := calendar_cell (x:=x) (K:=K) (q:=q) small start hr
  exact ⟨s i,s_pos i,le,eq⟩

theorem open_leg (E : Set ℝ≥0) (comp : IsCompact E) (r : ℝ≥0) (x a : ℝ) :
    IsOpen {z : ℝ × PathR | ∀ u ∈ E, |z.1 + z.2 (u-r) - x| < a} := by
  let F := fun z : (ℝ × PathR) × E => |z.1.1 + z.1.2 (z.2.val-r) - x|
  have hf : Continuous F := by unfold F; fun_prop
  have eq : {z : ℝ × PathR | ∀ u ∈ E, |z.1 + z.2 (u-r) - x| < a}ᶜ =
      Prod.fst '' (F ⁻¹' Ici a) := by
    ext z
    simp [F]
  have : CompactSpace E := isCompact_iff_compactSpace.mp comp
  rw [← isClosed_compl_iff,eq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_Ici.preimage hf)

theorem calendar_joint (t r v : ℝ≥0) (x K q : ℝ) (J : ℕ) :
    MeasurableSet {z : ℝ × PathR | ∀ u ∈ Icc r v,
      z.1 + coord (u-r) z.2 ∈ window t x K q J u} := by
  let E := fun i n => Icc r v ∩ (fun u : ℝ≥0 => u-t) ⁻¹'
    truncStage J i ((2-t : ℝ≥0) : ℝ) n
  have comp (i n : ℕ) : IsCompact (E i n) := by
    have hc : Continuous (fun u : ℝ≥0 => u-t) := by fun_prop
    exact isCompact_Icc.inter_right ((trunc_compact _ _ _ _).isClosed.preimage hc)
  have eq : {z : ℝ × PathR | ∀ u ∈ Icc r v,
      z.1 + coord (u-r) z.2 ∈ window t x K q J u} =
      ⋂ i ∈ Finset.Icc 1 J, ⋂ n, {z : ℝ × PathR | ∀ u ∈ E i n,
        |z.1 + z.2 (u-r) - x| < radius K q i} := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro pass i hi n u hu
      apply pass u hu.1 i hi
      rw [stage_union]
      exact mem_iUnion.mpr ⟨n,hu.2⟩
    · intro pass u hu i hi hit
      rw [stage_union] at hit
      obtain ⟨n,hn⟩ := mem_iUnion.mp hit
      exact pass i hi n u ⟨hu,hn⟩
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun n => (open_leg _ (comp i n) r x _).measurableSet

theorem calendar_schedule (small : s J ≤ 1/8) (start : (5:ℝ)/4 ≤ t)
    (hk : 0 < K) (x q : ℝ) :
    FarPair.Schedule PathR Wiener coord t x (window t x K q J) := by
  refine ⟨Wiener_brownian,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,_,eq⟩ := calendar_cell (x:=x) (K:=K) (q:=q) small start hu
    exact ⟨radius K q i,radius_pos hk q i,eq⟩
  · intro v _ r _ y
    exact (measurable_const (a:=y) |>.prodMk measurable_id) (calendar_joint t r v x K q J)
  · intro v _ r _
    exact (measurable_measure_prodMk_left (ν:=Wiener) (calendar_joint t r v x K q J)).ennreal_toReal

#print axioms calendar_step
#print axioms calendar_joint
#print axioms calendar_schedule
end DS5.RealRows
