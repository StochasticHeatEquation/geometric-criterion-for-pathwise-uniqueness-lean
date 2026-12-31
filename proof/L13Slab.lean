import L13Coord

/- Increments of the actual continuous coordinates, as elements of the
   original isometry. The same identity holds after restriction by
   every event known at the left endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Coordinate
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open OrderChain.Smooth (Frame)
set_option maxHeartbeats 700000

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T t s : ℝ≥0} {A : Set Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)

def slab (i : Fin R.width) (s t : ℝ≥0) : ScalarField Ω :=
  timeWindow s t (basisField R i)

lemma clip_slab (i : Fin R.width) (s t : ℝ≥0) :
    timeWindow s t (slab (Ω:=Ω) R i 0 t) = slab R i s t := by
  funext q ω y
  simp only [slab,timeWindow,mem_Ioc]
  have : (0:ℝ≥0) ≤ s := bot_le
  split_ifs <;> first | rfl | grind

lemma stop_slab (i : Fin R.width) (T : ℝ≥0) :
    stopField (fun _ => (T : WithTop ℝ≥0)) (slab (Ω:=Ω) R i 0 T) = slab R i 0 T := by
  rw [stop_eq]
  exact clip_slab R i 0 T

theorem projected_read (i : Fin R.width) (ht : t ≤ T) :
    (SpatialInput.integral R W T).scalar (basisField R i) t =ᵐ[P]
      fun ω => Real.sqrt 2 * beta R W i t ω := by
  have h := field R P F T i
  change WalshLine.scalar W T (SpatialInput.project R (basisField R i)) t =ᵐ[P] _
  rw [fixes,WalshLine.scalar_eq W h]
  let τ := fun _ : Ω => (T : WithTop ℝ≥0)
  have hs : IsStoppingTime F τ := isStoppingTime_const F T
  have hf : MemLp (zeroExtendField (stopField τ (slab R i 0 T))) 2
      (volume.prod (P.prod volume)) := by
    unfold τ
    rw [stop_slab]
    exact global R (F:=F) (P:=P) i 0 T
  have he := Unified.Gaussian.localIntegral_agrees_stop W
    (h.pred.timeWindow 0 T) (WalshLine.local_window h) hs hf t
  filter_upwards [he,finite R W i ht] with ω hw hβ
  apply congrArg (Real.sqrt 2 * ·)
  refine (hw (WithTop.coe_le_coe.mpr ht)).trans (Eq.trans ?_ hβ.symm)
  exact congrArg (fun z : Lp ℝ 2 P => z ω) (by
    congr 1
    exact stop_slab R (Ω:=Ω) i T)

def inc (i : Fin R.width) (s t : ℝ≥0) (ω : Ω) := beta R W i t ω - beta R W i s ω

def approx (i : Fin R.width) (T t : ℝ≥0) :=
  integralUpTo W ((pred R i).timeWindow 0 T) (global R (P:=P) (F:=F) i 0 T) t

lemma inc_eq (i : Fin R.width) (hst : s ≤ t) :
    inc R W i s t =ᵐ[P] (⇑(approx R W i t t - approx R W i t s)) := by
  filter_upwards [finite R W i (le_refl t),finite R W i hst,
    Lp.coeFn_sub (approx R W i t t) (approx R W i t s)] with ω ht hs he
  rw [inc,ht,hs,he,Pi.sub_apply]
  rfl

lemma inc_mem (i : Fin R.width) (hst : s ≤ t) : MemLp (inc R W i s t) 2 P :=
  (Lp.memLp _).ae_eq (inc_eq R W i hst).symm

lemma centered (i : Fin R.width) (hst : s ≤ t) (ha : MeasurableSet[F s] A) :
    ∫ ω in A, inc R W i s t ω ∂P = 0 := by
  rw [integral_congr_ae (ae_restrict_of_ae (inc_eq R W i hst))]
  exact integralUpTo_setIntegral_sub W _ _ hst ha

theorem event_read (i : Fin R.width) (hst : s ≤ t) (ha : MeasurableSet[F s] A) :
    ∃ x : (elementarySubspace P F).topologicalClosure,
      (x.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)]
        {p | p.2.1 ∈ A}.indicator (zeroExtendField (slab R i s t)) ∧
      (closureIntegral W x : Ω → ℝ) =ᵐ[P] A.indicator (inc R W i s t) := by
  obtain ⟨x,hx,hy⟩ := integralUpTo_event W ((pred R i).timeWindow 0 t)
    (global R (P:=P) (F:=F) i 0 t) hst ha
  refine ⟨x,?_,hy.trans ?_⟩
  · rw [← clip_slab R (Ω:=Ω) i s t]
    exact hx
  filter_upwards [finite R W i (le_refl t),finite R W i hst] with ω ht hs
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω,indicator_of_mem hω,inc,ht,hs]
  rw [indicator_of_notMem hω,indicator_of_notMem hω]

end OrderChain.Coordinate

#check OrderChain.Coordinate.event_read
#print axioms OrderChain.Coordinate.projected_read
#print axioms OrderChain.Coordinate.centered
#print axioms OrderChain.Coordinate.event_read
