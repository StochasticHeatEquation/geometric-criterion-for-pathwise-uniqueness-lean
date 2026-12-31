import G19JumpStrong
import G19PhysicalEnd

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.Theory10 Unified.Couple.Lip Unified.Conv Unified.Stable
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {R S T r t d : ℝ≥0} {K : Flow} {U : Set ℝ}
    {τ : Ω → WithTop ℝ≥0} {L : ℝ} {α : ℝ} {a : Stable.Index}
    {b u v f : Field Ω} {M N Z : ℝ≥0 → Ω → Conv.Space}

theorem clipped_compact (hb : BoundedMultiplier F t T a.val b) :
    ∃ U L, MeasurableSet U ∧ volume U ≠ ∞ ∧
      Multiplier F U (timeWindow t T b) L ∧ BoundedMultiplier F 0 T a.val (timeWindow t T b) := by
  obtain ⟨L,h⟩ := clipped_bound hb
  obtain ⟨B,supp⟩ := hb.support.resolve_left a.property.2.ne
  have sp : ∀ s w y, y ∉ Icc (-B) B → timeWindow t T b s w y = 0 := by
    intro s w y hy
    by_cases hs : s ∈ Ioc t T
    · simp only [timeWindow,ite_eq_left hs,supp s hs w y hy]
    simp [timeWindow,hs]
  exact ⟨Icc (-B) B,L,measurableSet_Icc,isCompact_Icc.measure_lt_top.ne,
    ⟨h.pred,h.nonneg,h.bound,sp⟩,h.pred,⟨L,h.nonneg,fun s _ => h.bound s⟩,
    .inr ⟨B,fun s _ => sp s⟩⟩

theorem full_input (K : Flow) (b u : Field Ω) (t T : ℝ≥0) :
    asField (Killed.drive (K.vector T) (timeWindow t T b) (timeWindow t T u)) =
      Theory10.drive (branch K) T (timeWindow t T b) (timeWindow t T u) := by
  funext s w y
  by_cases hs : 0 < s
  · simp only [asField,Killed.drive,read,Real.toNNReal_coe,Theory10.drive,branch,ite_eq_left hs]
  have h : s ∉ Ioc t T := fun he => hs (lt_of_le_of_lt (show 0 ≤ t from bot_le) he.1)
  simp only [asField,Killed.drive,read,Real.toNNReal_coe,Theory10.drive,ite_eq_right hs,
    timeWindow,ite_eq_right h,mul_zero,zero_smul]

theorem on_window (K : Flow) (b u : Field Ω) (t T : ℝ≥0) (P : Measure Ω) :
    equalOn P t T (Killed.drive (K.vector T) b u)
      (onPlane (Theory10.drive (branch K) T (timeWindow t T b) (timeWindow t T u))) := by
  rw [← full_input]
  have h := onPlane_asField (P:=P) (t:=t) (T:=T)
    (Killed.drive (K.vector T) (timeWindow t T b) (timeWindow t T u))
  filter_upwards [h] with w hw
  filter_upwards [hw,strip_mem t T] with p hp hs
  rw [← hp]
  simp only [Killed.drive,read,timeWindow,ite_eq_left hs]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}

theorem cut_jump (h : Witness D K T (timeWindow t T b) (timeWindow t T u) M) :
    markedGraph D Conv.basis t T
      (Theory10.drive (branch K) T (timeWindow t T b) (timeWindow t T u)) M := by
  obtain ⟨p,_,j⟩ := h
  refine ⟨p,j.1,j.2.1,fun i => ?_⟩
  let H := Theory10.drive (branch K) T (timeWindow t T b) (timeWindow t T u)
  let g := fun w s y => Tail.component Conv.basis H i s w y
  have e : markedSlice g t T univ = markedSlice g 0 T univ := by
    funext z
    by_cases hs : z.2.1 ∈ Ioc t T
    · have hs' : z.2.1 ∈ Ioc 0 T := ⟨lt_of_le_of_lt (show 0 ≤ t from bot_le) hs.1,hs.2⟩
      simp only [markedSlice,univ_inter,indicator_of_mem (mem_preimage.mpr hs),
        indicator_of_mem (mem_preimage.mpr hs')]
    have hz : H z.2.1 z.1 z.2.2.1 = 0 := by
      simp [H,Theory10.drive,timeWindow,hs]
    simp [markedSlice,indicator,g,Tail.component,hz]
  change Compensated D (markedSlice g t T univ) _
  rw [e]
  exact j.2.2 i

theorem marked_terminal (D : MarkedPRM a P F) (K : Flow)
    (hb : BoundedMultiplier F t T a.val b) (hu : good P F t T u) :
    ∃ M, Witness D K T (timeWindow t T b) (timeWindow t T u) M ∧
      operatorAt P t T (markedGraph D Conv.basis t T)
        (Killed.drive (K.vector T) b u) =ᵐ[P] M T := by
  obtain ⟨U,L,hU,hv,h,b'⟩ := clipped_compact hb
  have u' : good P F 0 T (timeWindow t T u) := by
    refine ⟨(clipped_good hu).pred,?_⟩
    have eq : strip 0 T = Clock.spaceTime T := by
      rw [strip_eq,spaceTime_eq,NNReal.coe_zero]
    rw [eq]
    exact (clipped_good hu).mem
  have hk := whole_bound K T
  have ip := Killed.drive_pred hk b'.pred_b u'.1
  have pr := asField_pred ip
  have fin := asField_clock (zero_lt_one.trans a.property.1) ip
    (drive_alpha a.property.2.le hk b' u')
  rw [full_input] at pr fin
  obtain ⟨M,j⟩ := Tail.jump_exists Conv.basis D pr MeasurableSet.univ fin
  have hw : Witness D K T (timeWindow t T b) (timeWindow t T u) M := ⟨pr,fin,j⟩
  exact ⟨M,hw,evaluate (marked_det D Conv.basis) (on_window K b u t T P) (cut_jump hw)⟩

theorem marked_unique (D : MarkedPRM a P F) (K : Flow)
    (hb : BoundedMultiplier F t T a.val b)
    (hu : good P F t T u) (hv : good P F t T v) {seed : Ω → Plane → ℝ}
    (eu : Equation K (markedGraph D Conv.basis t T) P t T seed b u)
    (ev : Equation K (markedGraph D Conv.basis t T) P t T seed b v) :
    ∀ᵐ w ∂P, read u w =ᵐ[strip t T] read v w := by
  obtain ⟨U,L,hU,hfin,h,_⟩ := clipped_compact hb
  obtain ⟨M,hm,e⟩ := marked_terminal D K hb hu
  obtain ⟨N,hn,d⟩ := marked_terminal D K hb hv
  have eq := marked_common hm hn (clipped_good hu) (clipped_good hv) h hU hfin (by
    filter_upwards [eu,ev,e,d] with w a c em en
    filter_upwards [a,c] with p hp hq
    change read (timeWindow t T u) w p - read (timeWindow t T v) w p = _
    rw [hp,hq,em,en,add_sub_add_left_eq_sub])
  filter_upwards [eq] with w hw
  filter_upwards [hw.filter_mono (ae_mono (strip_clock t T)),strip_mem t T] with p hp hs
  simpa only [slice,timeWindow,ite_eq_left hs,read] using hp

end SHEUnified.Group19.Killed.Full
end
