import G19Full
import Unified.LinearInputs16.WalshLine

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv

noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {V : Graph Ω Conv.Space} {S : Graph Ω ℝ}
    {K : Flow} {μ : Start Ω} {b u v' : Field Ω}

open Unified.LinearInputs16
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F}

/-- The actual Walsh vector at T only sees the windowed input; the
starting time in the local energy bound may be changed accordingly. -/
theorem window_match {A B : Integrand Ω Conv.Space} {M N : ℝ≥0 → Ω → Conv.Space}
    (e : Tail.window t T A = Tail.window 0 T B)
    (h : whiteGraph W Conv.basis t T A M)
    (k : whiteGraph W Conv.basis 0 T B N) : M T =ᵐ[P] N T := by
  obtain ⟨p,l,j⟩ := h
  obtain ⟨q,g,n⟩ := k
  have eq (i : Conv.indices) : ∀ᵐ w ∂P, ∀ s,
      Tail.gaussCoord W Conv.basis p l i s w = Tail.gaussCoord W Conv.basis q g i s w := by
    have hc := SHEG14.Restrict.local_congr_ae W
      ((Tail.component_pred Conv.basis p i).timeWindow t T)
      ((Tail.component_pred Conv.basis q i).timeWindow 0 T)
      (Tail.gaussCoord_local Conv.basis l i) (Tail.gaussCoord_local Conv.basis g i) (by
        filter_upwards with z
        have hz := congrFun (congrFun (congrFun e z.1.toNNReal) z.2.1) z.2.2
        have hi := congrArg (fun x => inner ℝ (Conv.basis i) x) hz
        simpa [timeWindow,Tail.component,Tail.window,apply_ite] using hi)
    filter_upwards [hc] with w hw s
    exact congrArg (Real.sqrt 2 * ·) (hw s)
  filter_upwards [j.2.2,n.2.2,ae_all_iff.mpr eq] with w hj hn hi
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hj,hn,hi]

theorem terminal (W : WhiteNoise P F) (K : Flow)
    (hb : BoundedMultiplier F t T 2 b) (hu : good P F t T u) :
    operatorAt P t T (whiteGraph W Conv.basis t T) (drive (K.vector T) b u) =ᵐ[P]
      (WalshLine.integral W T).vector
        (Theory10.drive (branch K) T (timeWindow t T b) (timeWindow t T u)) T := by
  obtain ⟨L,lb⟩ := clipped_bound hb
  have iw := (clipped_good hu).drive_input (branch K) lb
  have hw := Tail.walshMap_spec Conv.basis W iw.pred iw.clock_two
  have e := (WalshLine.spec W T).identify iw hw
  have ip := drive_pred (whole_bound K T) hb.pred_b hu.1
  have loc := asField_clock (by norm_num : (0:ℝ) < 2) ip
    (drive_alpha (le_refl (2:ℝ)) (whole_bound K T) hb hu)
  obtain ⟨M,j⟩ := Tail.walsh_exists Conv.basis W (asField_pred ip) loc
  have j' : whiteGraph W Conv.basis t T (asField (drive (K.vector T) b u))
      M := ⟨asField_pred ip,loc,j⟩
  exact (evaluate (white_det W Conv.basis) (onPlane_asField _) j').trans
    ((window_match (exact_window K b u t T) j' ⟨_,_,hw⟩).trans e.symm)

def Equation (K : Flow) (V : Graph Ω Conv.Space) (P : Measure Ω) (t T : ℝ≥0)
    (seed : Ω → Plane → ℝ) (b u : Field Ω) : Prop :=
  ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
    read (timeWindow t T u) w p =
      seed w p + (operatorAt P t T V (drive (K.vector T) b u) w) p

theorem white_unique (W : WhiteNoise P F) (K : Flow)
    (hb : BoundedMultiplier F t T 2 b)
    (hu : good P F t T u) (hv : good P F t T v') {seed : Ω → Plane → ℝ}
    (eu : Equation K (whiteGraph W Conv.basis t T) P t T seed b u)
    (ev : Equation K (whiteGraph W Conv.basis t T) P t T seed b v') :
    ∀ᵐ w ∂P, read u w =ᵐ[strip t T] read v' w := by
  obtain ⟨L,lb⟩ := clipped_bound hb
  have hw := WalshLine.spec W T
  have h := SHEUnified.Group19.Finite.arbitrary_seed
    (WalshLine.integral W T) hw.adapt (branchRows K) lb (clipped_good hu) (clipped_good hv)
    (seed:=seed)
    (by filter_upwards [eu,terminal W K hb hu] with w he hw'
        rw [← hw']
        exact he)
    (by filter_upwards [ev,terminal W K hb hv] with w he hw'
        rw [← hw']
        exact he)
  filter_upwards [h] with w hw'
  filter_upwards [hw'.filter_mono (ae_mono (strip_clock t T)),strip_mem t T] with p hp hs
  simpa only [Couple.Lip.slice,timeWindow,if_pos hs,read] using hp

end SHEUnified.Group19.Killed.Full
end
