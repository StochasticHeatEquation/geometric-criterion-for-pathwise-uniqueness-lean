import Unified.Theory15.UnitConvolution14

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14
open Unified.Theory15.AfterCut
open Unified.Tail
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {M N : ℝ≥0 → Ω → V}


open Unified.Local16.ClockRoot (Driver)

variable {d : Driver P F a} {U U' : ℝ≥0 → Ω → ℝ → V}


open scoped SHEG14.Restrict.Slab
open SHEG14.Restrict (Same)
open SHEG14.Restrict.Slab (push push_pred push_finite process embed move_white move_jump)
variable {K : ℝ≥0 → Ω → ℝ → ℝ}

def EqualOnQ (P : Measure Ω) (H K : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ᵐ z : Ω × ℝ × ℝ ∂P.prod Q, H z.2.1.toNNReal z.1 z.2.2 = K z.2.1.toNNReal z.1 z.2.2

theorem EqualOnQ.charge (he : EqualOnQ P H K) (a : ℝ) :
    UnitNoise14.charge a H =ᵐ[P] UnitNoise14.charge a K := by
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω h
  unfold UnitNoise14.charge
  rw [← Q_box]
  apply eLpNorm_congr_ae
  filter_upwards [h] with z hz
  change decay z * base H ω z = decay z * base K ω z
  rw [base,base,hz]

/-- Work on the original product quotient. The zero extension before time
zero matters because replacing negative real times by their positive part
would otherwise give the entire half-line the value of the input at zero. -/
theorem EqualOnQ.same (hp : Tail.Pred F H) (hq : Tail.Pred F K) (he : EqualOnQ P H K) :
    Same P (push (T:=1) (input (onEvent univ H))) (push (T:=1) (input (onEvent univ K))) := by
  have hp' := push_pred (T:=1) (inputs (event_pred hp (G:=univ) MeasurableSet.univ)).2.1
  have hq' := push_pred (T:=1) (inputs (event_pred hq (G:=univ) MeasurableSet.univ)).2.1
  unfold Same
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hp'.meas hq'.meas)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hw
  rw [Q,AfterCut.slab_eq,Measure.restrict_prod_eq_prod_univ,
    ← Measure.volume_eq_prod ℝ ℝ] at hw
  filter_upwards [(ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hw]
    with z hz
  by_cases ht : z.1.toNNReal ∈ Ioc (0:ℝ≥0) 1
  · have h : H z.1.toNNReal ω z.2 = K z.1.toNNReal ω z.2 :=
      hz ⟨⟨Real.toNNReal_pos.mp ht.1,Real.toNNReal_le_iff_le_coe.mp ht.2⟩,trivial⟩
    simp only [push,input,onEvent,Tail.mask,indicator_of_mem (mem_univ ω),Tail.window,if_pos ht,h]
  · simp only [push,input,onEvent,Tail.mask,indicator_of_mem (mem_univ ω),Tail.window,if_neg ht]

theorem same_process (p : Tail.Pred F U) (q : Tail.Pred F U')
    (f : ∀ᵐ ω ∂P, Tail.clock a 0 1 U ω ≠ ∞)
    (g : ∀ᵐ ω ∂P, Tail.clock a 0 1 U' ω ≠ ∞)
    (he : Same P (push (T:=1) U) (push (T:=1) U'))
    (j : Realizes d U M) (k : Realizes d U' N) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  have h : ∀ᵐ ω ∂P, ∀ t, process (T:=1) M t ω = process (T:=1) N t ω := by
    cases d with
    | white W =>
      obtain ⟨_,_,j⟩ := j
      obtain ⟨_,_,k⟩ := k
      have hm := move_white (T:=1) j
      have hn := move_white (T:=1) k
      exact (he.walsh (q:=push_pred (T:=1) q) (push_finite (T:=1) g) hm).unique hn
    | @marked δ D =>
      change Tail.Jump (AfterCut.basis 0 1) D U 0 1 univ M at j
      change Tail.Jump (AfterCut.basis 0 1) D U' 0 1 univ N at k
      have hm := move_jump (T:=1) p f j
      have hn := move_jump (T:=1) q g k
      exact (he.jump (push_pred (T:=1) p) (push_pred (T:=1) q)
        (push_finite (T:=1) g) hm).unique hn
  filter_upwards [h] with ω hw t
  exact (embed 1).injective (hw t)

theorem same_on_Q (hp : Tail.Pred F H) (hq : Tail.Pred F K)
    (he : EqualOnQ P H K) (hf : (∫⁻ ω, charge a H ω ∂P) ≠ ∞)
    (j : Convolution d H M) (k : Convolution d K N) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  have hg : (∫⁻ ω, charge a K ω ∂P) ≠ ∞ := by
    rw [← lintegral_congr_ae (he.charge a)]
    exact hf
  obtain ⟨M',j',_⟩ := construct_event d hp (G:=univ) MeasurableSet.univ
    (by rwa [Measure.restrict_univ])
  obtain ⟨N',k',_⟩ := construct_event d hq (G:=univ) MeasurableSet.univ
    (by rwa [Measure.restrict_univ])
  have h := same_process j'.pred k'.pred j'.finite k'.finite (he.same hp hq) j'.actual k'.actual
  filter_upwards [h,j.restrict MeasurableSet.univ j',k.restrict MeasurableSet.univ k']
    with ω hw hm hn t
  simpa only [hm,hn,indicator_of_mem (mem_univ ω)] using hw t


end Unified.Theory15.UnitNoise14
