import Unified.Local17.HeatDescent
import Unified.Local17.UnitTrace

/-! The same constant works for every admissible b and nonzero start.
The number of bands depends on γ only. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open Bands

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {K : Law} {b α γ k C : ℝ} {n : ℕ}

/-- The strict and closed lower passage events are observed on the
solution's filtration. For the closed bound the running infimum counts
left limits as well, and controls all actual visits. -/
def stoppedRead (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (K : Law) (b : ℝ) (μ : State) (A : ℝ) : Prop :=
  let T := (1-b).toNNReal
  ∃ H : ℝ≥0 → Ω → ℝ, Adapted F H ∧
    (∀ s ≤ T, H s =ᵐ[P] fun w => moment (X s w) (1-s)) ∧
    (∀ᵐ w ∂P, below H T (Z μ/2) w ≤ T →
      ∃ t ≤ T, below H T (Z μ/2) w = t ∧ H t w = Z μ/2) ∧
    IsStoppingTime F (below H T (Z μ/2)) ∧ IsStoppingTime F (floorStop H T (Z μ/2)) ∧
    down K b μ.val ≤ P.real {w | floorStop H T (Z μ/2) w ≤ T} ∧
    P.real {w | floorStop H T (Z μ/2) w ≤ T} ≤ A * ((1+Z μ)/2)^(-32:ℝ)

theorem unit_descent (μ : State) (hz : 1 ≤ Z μ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ))
    (ad : Adapted F X) (mean : heatProjection P F X) (tr : devTransition P F X k γ C)
    (law : P.map (X (1-b).toNNReal) = K (1-b).toNNReal μ.val)
    (trace : heatTrace P F μ.val X 1 k 0 (1-b).toNNReal) :
    down K b μ.val ≤ (8*((n:ℝ)+1)*C)^n * ((1+Z μ)/2)^(-32:ℝ) := by
  let T := (1-b).toNNReal
  have pt : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hb.2)
  have e : 1-(T:ℝ) = b := by
    rw [show (T:ℝ) = 1-b from Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_sub_cancel]
  have ht : (T:ℝ) < 1 := by linarith [hb.1]
  have eq : Bands.heatRead 1 k 1 0 μ.val = Z μ := by simp [Bands.heatRead,centered,Z]
  have h := heatDescent ad mean tr hc hg pt ht trace
    (eq.symm ▸ (zero_lt_one.trans_le hz) : 0 < Bands.heatRead 1 k 1 0 μ.val) n
  dsimp only at h
  rw [eq,e] at h
  simp only [Bands.heatRead,Real.one_rpow,one_mul,centered] at h
  rw [down,← law,map_measureReal_apply ad.measurable
    (measurableSet_le (moment_meas hb.1) measurable_const)]
  exact h.trans (descentOrder hz hc hg hn)

variable [F.IsRightContinuous] [F.IsComplete P]

theorem unit_passage (μ : State) (hz : 1 ≤ Z μ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ))
    (ad : Adapted F X) (mean : heatProjection P F X) (tr : devTransition P F X k γ C)
    (law : P.map (X (1-b).toNNReal) = K (1-b).toNNReal μ.val)
    (trace : heatTrace P F μ.val X 1 k 0 (1-b).toNNReal) :
    stoppedRead P F X K b μ ((8*((n:ℝ)+1)*C)^n) := by
  let T := (1-b).toNNReal
  have pt : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hb.2)
  have e : 1-(T:ℝ) = b := by
    rw [show (T:ℝ) = 1-b from Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_sub_cancel]
  have ht : (T:ℝ) < 1 := by linarith [hb.1]
  obtain ⟨H,ha,reg,eq⟩ := trace
  have rc := reg.mono fun w hw => hw.1
  have read (s : ℝ≥0) (hs : s ≤ T) :
      H s =ᵐ[P] fun w => moment (X s w) (1-s) := by
    simpa only [Real.one_rpow,one_mul,centered] using eq s hs
  refine ⟨H,ha,read,?_,below_stop ha rc T _,floor_stop ha rc T _,?_,?_⟩
  · filter_upwards [reg] with w hw
    apply below_at hw.1 hw.2.1
    have start : H 0 w = Z μ := by simpa only [Real.one_rpow,one_mul,centered,Z] using hw.2.2
    linarith
  · rw [down,← law,map_measureReal_apply ad.measurable
      (measurableSet_le (moment_meas hb.1) measurable_const)]
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [read T le_rfl] with w hw
    intro he
    apply floor_closed (le_refl T)
    rw [hw,e]
    exact he
  · have pos := zero_lt_one.trans_le hz
    refine (bandFloor ha (readProjection mean ht pt k 0).1 ?_
      (heatBandMeans ad mean tr hc hg ht eq (Z μ)) (by positivity) pos n).trans
      (descentOrder hz hc hg hn)
    filter_upwards [reg] with w hw
    exact ⟨hw.1,hw.2.1,by simpa only [Real.one_rpow,one_mul,centered,Z] using hw.2.2.ge⟩

theorem actual_passage (actual : actualLaw.{v} K α γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b ∈ Ioo (0:ℝ) 1, ∀ μ : State, 1 ≤ Z μ →
      ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : Paths.Process Ω)
        (u : Paths.Field Ω), Paths.PathData P F α μ.val X u ∧
        (∀ t, P.map (X t) = K t μ.val) ∧ (∀ t, Shift.Transition P F X t (K t)) ∧
        stoppedRead P F X K b μ A := by
  obtain ⟨C,hc,dev⟩ := actual_deviation actual
  have hg : 0 ≤ γ ∧ γ < 1 := by
    rcases actual with ⟨hg,_⟩ | ⟨a,hg,_⟩
    · exact ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hg.1,hg.2⟩
    · exact ⟨(one_div_nonneg.mpr (zero_le_one.trans a.property.1.le)).trans hg.1,hg.2⟩
  obtain ⟨n,hn⟩ := enoughBands hg.2
  refine ⟨(8*((n:ℝ)+1)*C)^n,by positivity,?_⟩
  intro b hb μ hz
  rcases actual with ⟨h,rfl,rfl,ex⟩ | ⟨a,h,rfl,rfl,ex⟩
  · obtain ⟨Ω,m,P,pr,F,ir,ic,W,X,u,sol⟩ := ex μ.val μ.property
    refine ⟨Ω,m,P,pr,F,X,u,sol.paths,Shift.white_from_state (Shift.white_start_iff.mp sol).2,
      Shift.white_transition sol,?_⟩
    exact unit_passage μ hz hb hc hg.1 hn sol.paths.adapted (white_projection sol)
      (fun d => ⟨_,inferInstance,Shift.white_transition sol d,dev d⟩)
      (Shift.white_from_state (Shift.white_start_iff.mp sol).2 _)
      (white_trace sol hb (powerIndex 2 γ))
  · obtain ⟨Ω,m,P,pr,F,ir,ic,D,X,u,sol⟩ := ex μ.val μ.property
    refine ⟨Ω,m,P,pr,F,X,u,sol.paths,Shift.jump_from_state (Shift.jump_start_iff.mp sol).2,
      Shift.jump_transition sol,?_⟩
    exact unit_passage μ hz hb hc hg.1 hn sol.paths.adapted (jump_projection sol)
      (fun d => ⟨_,inferInstance,Shift.jump_transition sol d,dev d⟩)
      (Shift.jump_from_state (Shift.jump_start_iff.mp sol).2 _)
      (jump_trace sol hb (powerIndex a.val γ))

theorem actual_tail32 (actual : actualLaw.{v} K α γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b ∈ Ioo (0:ℝ) 1, ∀ μ : State, 1 ≤ Z μ →
      down K b μ.val ≤ A * ((1+Z μ)/2)^(-32:ℝ) := by
  obtain ⟨A,ha,h⟩ := actual_passage actual
  refine ⟨A,ha,?_⟩
  intro b hb μ hz
  obtain ⟨Ω,m,P,pr,F,X,u,_,_,_,H,_,_,_,_,_,lo,hi⟩ := h b hb μ hz
  exact lo.trans hi

theorem actual_tail26 (actual : actualLaw.{v} K α γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ioo (0:ℝ) 1, tail26 K b C := by
  obtain ⟨A,ha,h⟩ := actual_tail32 actual
  exact ⟨(1+A)*2^32,by positivity,fun b hb => actual_descent actual ha (h b hb)⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.stoppedRead
#print axioms Unified.Local17.Physical.stoppedRead
#check Unified.Local17.Physical.unit_descent
#print axioms Unified.Local17.Physical.unit_descent
#check Unified.Local17.Physical.unit_passage
#print axioms Unified.Local17.Physical.unit_passage
#check Unified.Local17.Physical.actual_passage
#print axioms Unified.Local17.Physical.actual_passage
#check Unified.Local17.Physical.actual_tail32
#print axioms Unified.Local17.Physical.actual_tail32
#check Unified.Local17.Physical.actual_tail26
#print axioms Unified.Local17.Physical.actual_tail26
