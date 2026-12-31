import JointTransport.Limit
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/- The limiting upper bounds on the heat moments are consequences of the
original records and weak convergence. They are not absorption hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY)

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

theorem profile_local {q : ℕ → Profile} {p : Profile}
    (lim : Tendsto q atTop (𝓝 p)) : localL1 (fun n => read (q n)) (read p) := by
  intro m
  have h : Tendsto (fun n => (q n).val m) atTop (𝓝 (p.val m)) :=
    (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp lim)) m
  have hd := (h.sub (tendsto_const_nhds (x := p.val m))).norm
  rw [sub_self,norm_zero] at hd
  refine hd.congr' (Eventually.of_forall fun n => ?_)
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((q n).val m) (p.val m),read_cut (q n) m,read_cut p m]
    with x hx hx' hx''
  simp only [hx,Pi.sub_apply,hx',hx'',Real.norm_eq_abs]

theorem profile_level_limit {q : ℕ → Profile} {p : Profile} {y : ℕ → ℝ}
    (lim : Tendsto q atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 L))
    (h : ∀ n, atLevel (read (q n)) (y n)) : atLevel (read p) L := by
  letI := Theory06.Vague.density_finite (read_pos p)
  have hv := Theory06.Vague.local_vague (fun n => read_pos (q n)) (read_pos p)
    (profile_local lim)
  exact ⟨read_pos p, Theory06.Vague.vague_Y
    (fun n => Theory06.Vague.density_finite (read_pos (q n))) hv
    (fun n => (h n).2.1) (fun n => (h n).2.2) hy⟩

def levels : Set Slice :=
  {z | atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2}

theorem levels_closed : IsClosed levels := by
  apply IsSeqClosed.isClosed
  intro q z hq lim
  exact ⟨profile_level_limit ((continuous_fst.comp continuous_fst).tendsto z |>.comp lim) ((continuous_fst.comp continuous_snd).tendsto z |>.comp lim) (fun n => (hq n).1),
    profile_level_limit ((continuous_snd.comp continuous_fst).tendsto z |>.comp lim) ((continuous_snd.comp continuous_snd).tendsto z |>.comp lim) (fun n => (hq n).2)⟩

theorem record_level {p : Profile} {μ : FM} {l : ℝ}
    (eq : density (read p) = (μ : Measure ℝ)) (hm : l = moment μ 128) :
    atLevel (read p) l := by
  refine ⟨read_pos p,?_⟩
  rw [eq,hm]
  exact ⟨Theory06.Vague.moment_int μ (by norm_num),le_rfl⟩

theorem records.levels_ae {w : Pair.{v} i γ L} {Q : ProbabilityMeasure Slice}
    (h : records k s w Q) : ∀ᵐ z ∂(Q : Measure Slice), z ∈ levels := by
  obtain ⟨x,hx,he,ha⟩ := h
  rw [← he]
  apply (ae_map_iff hx.aemeasurable levels_closed.measurableSet).mpr
  filter_upwards [ha] with a h
  exact ⟨record_level h.1 h.2.2.1,record_level h.2.1 h.2.2.2⟩

theorem closed_support {S : Set Slice} {Q : ℕ → ProbabilityMeasure Slice}
    {R : ProbabilityMeasure Slice} (hs : IsClosed S)
    (lim : Tendsto Q atTop (𝓝 R)) (h : ∀ n, ∀ᵐ z ∂(Q n : Measure Slice), z ∈ S) :
    ∀ᵐ z ∂(R : Measure Slice), z ∈ S := by
  have hz (n : ℕ) : (Q n : Measure Slice) Sᶜ = 0 := ae_iff.mp (h n)
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim hs.isOpen_compl
  simp only [hz,liminf_const] at hp
  exact ae_iff.mpr (nonpos_iff_eq_zero.mp hp)

theorem limiting_levels {p : ℕ → Pair.{v} i γ L} {Q : ℕ → ProbabilityMeasure Slice}
    {R : ProbabilityMeasure Slice} (h : ∀ n, records k s (p n) (Q n))
    (lim : Tendsto Q atTop (𝓝 R)) :
    ∀ᵐ z ∂(R : Measure Slice), atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2 :=
  closed_support levels_closed lim fun n => (h n).levels_ae

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.profile_local
#print axioms Unified.JointTransport.Rigidity.profile_local
#check @Unified.JointTransport.Rigidity.profile_level_limit
#print axioms Unified.JointTransport.Rigidity.profile_level_limit
#check @Unified.JointTransport.Rigidity.levels_closed
#print axioms Unified.JointTransport.Rigidity.levels_closed
#check @Unified.JointTransport.Rigidity.record_level
#print axioms Unified.JointTransport.Rigidity.record_level
#check @Unified.JointTransport.Rigidity.records.levels_ae
#print axioms Unified.JointTransport.Rigidity.records.levels_ae
#check @Unified.JointTransport.Rigidity.closed_support
#print axioms Unified.JointTransport.Rigidity.closed_support
#check @Unified.JointTransport.Rigidity.limiting_levels
#print axioms Unified.JointTransport.Rigidity.limiting_levels
