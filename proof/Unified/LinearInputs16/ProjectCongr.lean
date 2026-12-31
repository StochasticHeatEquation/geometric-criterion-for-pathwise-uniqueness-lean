import Unified.LinearInputs16.ProjectVRep
import Unified.LinearInputs16.WalshLine
import Unified.LinearUnique16.Scalar
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {G : Input Ω} {f g : ScalarField Ω}
    (Q : Spatial →L[ℝ] Spatial) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)

theorem read_toLp (x : Space) {s : ℝ≥0} {ω : Ω}
    (hv : MemLp (G s ω) 2 volume) (hs : MemLp (coord x G s ω) 2 volume) :
    read x (hv.toLp _) = hs.toLp _ := by
  apply Lp.ext
  filter_upwards [read_ae x (hv.toLp _),hv.coeFn_toLp,hs.coeFn_toLp] with y ha hb hc
  rw [ha,hb,hc]
  rfl

theorem coord_rep_section (h : InputL2 P F T G) (x : Space)
    {s : ℝ≥0} {ω : Ω}
    (hv : MemLp (G s ω) 2 volume) (hs : MemLp (coord x G s ω) 2 volume) :
    coord x (vrep (F:=F) (liftL Q hQ) G) s ω =ᵐ[volume] rep (F:=F) Q (coord x G) s ω := by
  have hp := vrep_ae (liftL Q hQ) h.pred s ω
  rw [sectionLp_good (f:=vparam G) (z:=(s,ω)) hv,liftL_apply] at hp
  have hr := rep_ae Q (h.coord_mem x).pred s ω
  rw [sectionLp_good (f:=param (coord x G)) (z:=(s,ω)) hs] at hr
  change rep (F:=F) Q (coord x G) s ω =ᵐ[volume] Q (hs.toLp (coord x G s ω)) at hr
  change vrep (F:=F) (liftL Q hQ) G s ω =ᵐ[volume] lift Q (hv.toLp (G s ω)) at hp
  rw [← read_toLp x hv hs,← lift_read_all Q hQ] at hr
  filter_upwards [hp,hr,read_ae x (lift Q (hv.toLp _))] with y ha hb hc
  change ⟪x,vrep (F:=F) (liftL Q hQ) G s ω y⟫ = _
  rw [ha,hb,hc]

theorem spaceTime_congr {f g : ScalarField Ω}
    (hp : PredictableField F f) (hq : PredictableField F g)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Ioc (0:ℝ) T),
        f s.toNNReal ω =ᵐ[volume] g s.toNNReal ω) :
    ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime T] slice g ω := by
  filter_upwards [h] with ω hw
  rw [Clock.spaceTime]
  have hm := measurableSet_eq_fun (slice_meas (show Tail.Pred F f from hp) ω)
    (slice_meas (show Tail.Pred F g from hq) ω)
  exact (Measure.ae_prod_iff_ae_ae hm).mpr hw

theorem coord_rep (h : InputL2 P F T G) (x : Space) :
    ∀ᵐ ω ∂P, slice (coord x (vrep (F:=F) (liftL Q hQ) G)) ω =ᵐ[Clock.spaceTime T]
      slice (rep (F:=F) Q (coord x G)) ω := by
  have hv : InputL2 P F T (vrep (F:=F) (liftL Q hQ) G) :=
    vrep_inputL2 _ h (lift_bound Q hQ)
  apply spaceTime_congr (hv.coord_mem x).pred (rep_pred Q (h.coord_mem x).pred)
  filter_upwards [vgood_section_ae h,good_section_ae (h.coord_mem x)] with ω ha hb
  filter_upwards [ha,hb] with s hs ht
  exact coord_rep_section Q hQ h x hs ht

end Unified.LinearInputs16.Project
#print axioms Unified.LinearInputs16.Project.coord_rep
