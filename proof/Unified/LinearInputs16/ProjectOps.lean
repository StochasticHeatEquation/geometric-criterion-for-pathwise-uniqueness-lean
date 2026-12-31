import Unified.LinearInputs16.ProjectCongr
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {f g : ScalarField Ω} {σ : Ω → ℝ≥0}
    (Q : Spatial →L[ℝ] Spatial)

theorem rep_sub (hf : FieldL2 P F T f) (hg : FieldL2 P F T g) :
    ∀ᵐ ω ∂P, slice (rep (F:=F) Q (f-g)) ω =ᵐ[Clock.spaceTime T]
      slice (rep (F:=F) Q f - rep (F:=F) Q g) ω := by
  have hp : PredictableField F (rep (F:=F) Q f - rep (F:=F) Q g) := by
    exact (rep_pred Q hf.pred).sub (rep_pred Q hg.pred)
  apply spaceTime_congr (rep_pred Q (hf.sub hg).pred) hp
  filter_upwards [good_section_ae hf,good_section_ae hg] with ω ha hb
  filter_upwards [ha,hb] with s h1 h2
  have h3 : MemLp ((f-g) s.toNNReal ω) 2 volume := h1.sub h2
  have h4 := rep_ae Q (hf.sub hg).pred s.toNNReal ω
  have h5 := rep_ae Q hf.pred s.toNNReal ω
  have h6 := rep_ae Q hg.pred s.toNNReal ω
  rw [sectionLp_good (f:=param (f-g)) (z:=(s.toNNReal,ω)) h3] at h4
  rw [sectionLp_good (f:=param f) (z:=(s.toNNReal,ω)) h1] at h5
  rw [sectionLp_good (f:=param g) (z:=(s.toNNReal,ω)) h2] at h6
  change rep (F:=F) Q (f-g) s.toNNReal ω =ᵐ[volume] Q ((h1.sub h2).toLp _) at h4
  change rep (F:=F) Q f s.toNNReal ω =ᵐ[volume] Q (h1.toLp _) at h5
  change rep (F:=F) Q g s.toNNReal ω =ᵐ[volume] Q (h2.toLp _) at h6
  rw [MemLp.toLp_sub h1 h2,map_sub] at h4
  filter_upwards [h4,h5,h6,Lp.coeFn_sub (Q (h1.toLp _)) (Q (h2.toLp _))] with y a b c d
  change rep (F:=F) Q (f-g) s.toNNReal ω y = rep (F:=F) Q f s.toNNReal ω y - rep (F:=F) Q g s.toNNReal ω y
  rw [a,b,c,d]
  rfl

theorem rep_stop (hf : FieldL2 P F T f) (hs : IsStoppingTime F (liftTime σ)) :
    ∀ᵐ ω ∂P, slice (rep (F:=F) Q (stopField (liftTime σ) f)) ω =ᵐ[Clock.spaceTime T]
      slice (stopField (liftTime σ) (rep (F:=F) Q f)) ω := by
  have hstop := Unique.stop_l2 hf hs
  apply spaceTime_congr (rep_pred Q hstop.pred) ((rep_pred Q hf.pred).stopField hs)
  filter_upwards [good_section_ae hf] with ω hw
  filter_upwards [hw] with s hm
  have hp := rep_ae Q hstop.pred s.toNNReal ω
  have hq := rep_ae Q hf.pred s.toNNReal ω
  by_cases hc : 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω
  · have he : stopField (liftTime σ) f s.toNNReal ω = f s.toNNReal ω := by
      funext y
      simp only [stopField,if_pos hc]
    have hm' : MemLp (stopField (liftTime σ) f s.toNNReal ω) 2 volume := by rw [he]; exact hm
    rw [sectionLp_good (f:=param (stopField (liftTime σ) f)) (z:=(s.toNNReal,ω)) hm'] at hp
    rw [sectionLp_good (f:=param f) (z:=(s.toNNReal,ω)) hm] at hq
    change rep (F:=F) Q f s.toNNReal ω =ᵐ[volume] Q (hm.toLp _) at hq
    have he' : hm'.toLp _ = hm.toLp _ := MemLp.toLp_congr hm' hm (by rw [he])
    change rep (F:=F) Q (stopField (liftTime σ) f) s.toNNReal ω =ᵐ[volume] Q (hm'.toLp _) at hp
    rw [he'] at hp
    filter_upwards [hp,hq] with y ha hb
    change rep (F:=F) Q (stopField (liftTime σ) f) s.toNNReal ω y = _
    rw [ha,stopField,if_pos hc,hb]
  · have he : stopField (liftTime σ) f s.toNNReal ω = 0 := by
      funext y
      simp only [stopField,if_neg hc,Pi.zero_apply]
    have hm' : MemLp (stopField (liftTime σ) f s.toNNReal ω) 2 volume := by rw [he]; exact MemLp.zero
    rw [sectionLp_good (f:=param (stopField (liftTime σ) f)) (z:=(s.toNNReal,ω)) hm'] at hp
    have he' : hm'.toLp _ = (0:Spatial) := by
      rw [← MemLp.toLp_zero (MemLp.zero : MemLp (0:ℝ→ℝ) 2 volume)]
      exact MemLp.toLp_congr hm' MemLp.zero (by rw [he])
    change rep (F:=F) Q (stopField (liftTime σ) f) s.toNNReal ω =ᵐ[volume] Q (hm'.toLp _) at hp
    rw [he',map_zero] at hp
    filter_upwards [hp,Lp.coeFn_zero ℝ 2 volume] with y ha hb
    rw [stopField,if_neg hc,ha,hb]
    rfl

end Unified.LinearInputs16.Project
#print axioms Unified.LinearInputs16.Project.rep_sub
#print axioms Unified.LinearInputs16.Project.rep_stop
