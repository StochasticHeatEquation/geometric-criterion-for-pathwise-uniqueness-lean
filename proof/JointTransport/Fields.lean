import JointTransport.Limit
import Unified.Local17.GaussianPaths
import Unified.Local17.PinJointReduced
import Unified.Local17.PinJointFlow

/- Positive slices are first read in the original variables. On a common
full Lebesgue time set the predictable left densities represent the current
states. Both height and spatial factors are retained in the observable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density)
open G17Closed.Joint (left_iff_current predictable_measurable)

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k t s : ℝ} {I : Set ℝ} {m : ℕ}

def spatial (s : ℝ) := (Real.sqrt (1-s))⁻¹

theorem spatial_ne (hs : s < 1) : spatial s ≠ 0 :=
  inv_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne'

theorem cover_window (hi : IsCompact I) (b : ℝ) :
    ∃ m, MapsTo (fun x => b*x) I (window m) := by
  obtain ⟨C,hC⟩ := (hi.image (show Continuous (fun x : ℝ => |b*x|) by fun_prop)).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt C
  exact ⟨m,fun x hx => abs_le.mp ((hC (mem_image_of_mem _ hx)).trans hm.le)⟩

theorem unzoom {p : Profile} {μ : FM} {f : ℝ → ℝ≥0}
    (hs : s < 1) (mf : Measurable f) (eq : (μ : Measure ℝ) = Paths.densityMeasure f)
    (hz : density (read p) = (focus (1-s) k 0 μ : Measure ℝ))
    (sub : MapsTo (fun x => spatial s*x) I (window m)) :
    ∀ᵐ x ∂volume.restrict I, (1-s)^k * p.val m (spatial s*x) = (f x : ℝ) := by
  have h := sub_pos.mpr hs
  have a := Zoom.focus_density (Real.toNNReal_pos.mpr h) k 0 mf eq
  rw [Real.coe_toNNReal _ h.le] at a
  let d := fun z => ((1-s)^(-k)).toNNReal * f (0 + Real.sqrt (1-s)*z)
  have md : Measurable d := measurable_const.mul (mf.comp (by fun_prop))
  have hden : density (read p) = Paths.densityMeasure d := hz.trans a
  have hco : ∀ᵐ x ∂volume, ENNReal.ofReal (read p x) = (d x : ℝ≥0∞) :=
    (withDensity_eq_iff_of_sigmaFinite
      (read_pos p).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      md.coe_nnreal_ennreal.aemeasurable).mp hden
  have rep : ∀ᵐ x ∂volume, read p x = (d x : ℝ) := by
    filter_upwards [hco,(read_pos p).2] with x hx hp
    have hz' := congrArg ENNReal.toReal hx
    simpa [ENNReal.toReal_ofReal hp] using hz'
  have qm := (rescale_qmp (spatial_ne hs)).restrict sub
  filter_upwards [qm.ae (read_cut p m),qm.ae (ae_restrict_of_ae rep)] with x hx hd
  have pp := Real.rpow_pos_of_pos h k
  have ps := (Real.sqrt_pos.mpr h).ne'
  rw [hx,hd]
  unfold d spatial
  rw [zero_add,← mul_assoc,mul_inv_cancel₀ ps,one_mul,NNReal.coe_mul,
    Real.coe_toNNReal _ (Real.rpow_nonneg h.le _),Real.rpow_neg h.le,
    ← mul_assoc,mul_inv_cancel₀ pp.ne',one_mul]

def current (w : Pair.{v} i γ L) (s : ℝ) :=
  ∀ᵐ a ∂w.P, (w.X s.toNNReal a : Measure ℝ) = Paths.densityMeasure (w.u s.toNNReal a) ∧
    (w.U s.toNNReal a : Measure ℝ) = Paths.densityMeasure (w.v s.toNNReal a)

theorem common_times (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (w : ℕ → Pair.{v} i γ L) (t : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) t), ∀ n, current (w n) s := by
  apply ae_all_iff.mpr
  intro n
  obtain ⟨x,y⟩ := marginals hg (w n).common
  have ax := (left_iff_current (fun _ => x.1.adapted.measurable) x.1.cadlag).mp x.1.leftDensity
  have ay := (left_iff_current (fun _ => y.1.adapted.measurable) y.1.cadlag).mp y.1.leftDensity
  apply ae_restrict_of_ae_restrict_of_subset (show Ioo (0:ℝ) t ⊆ Ioi 0 from fun _ h => h.1)
  exact Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ax.and ay))

def rawSlice (I : Set ℝ) (w : Pair.{v} i γ L) (s : ℝ) (a : w.Ω) :=
  ∫ x in I, trunc γ ((w.u s.toNNReal a x : ℝ) - (w.v s.toNNReal a x : ℝ))

def sliceMean (I : Set ℝ) (w : Pair.{v} i γ L) (s : ℝ) :=
  ∫ a, rawSlice I w s a ∂w.P

theorem raw_meas (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hp : 0 < γ) (w : Pair.{v} i γ L) (I : Set ℝ) :
    Measurable (Function.uncurry (rawSlice I w)) := by
  obtain ⟨a,b⟩ := marginals hg w.common
  have h (u : Paths.Field w.Ω) (hu : Paths.PredictableField w.F.predictable u) :
      Measurable (fun z : (ℝ × w.Ω) × ℝ => (u z.1.1.toNNReal z.1.2 z.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((predictable_measurable w.F hu).comp
      (show Measurable (fun z : (ℝ × w.Ω) × ℝ => ((z.1.1.toNNReal,z.1.2),z.2)) by fun_prop))
  exact (((trunc_cont hp).measurable.comp
    ((h w.u a.1.predictable).sub (h w.v b.1.predictable))).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict I)).measurable

theorem raw_bound (hi : IsCompact I) (w : Pair.{v} i γ L) (s : ℝ) (a : w.Ω) :
    ‖rawSlice I w s a‖ ≤ volume.real I := by
  letI : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hi.measure_lt_top⟩
  unfold rawSlice
  refine (norm_integral_le_of_norm_le_const (C:=1) (ae_of_all _ fun _ => trunc_bound _ _)).trans ?_
  simp

theorem slice_eq (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hp : 0 < γ) (hi : IsCompact I) (hs : s < 1)
    {w : Pair.{v} i γ L} (hc : current w s) {Q : ProbabilityMeasure Slice}
    (hw : records k s w Q)
    (sub : MapsTo (fun x => spatial s*x) I (window m)) :
    sliceMean I w s = ∫ z, observable I γ ((1-s)^k) (spatial s) z
      ∂(Q.map (project m) : Measure (Cut m)) := by
  obtain ⟨x,hx,eq,law⟩ := hw
  have hobs : Measurable (observable (n:=m) I γ ((1-s)^k) (spatial s)) :=
    (observable_cont hi hp (spatial_ne hs) sub).measurable
  rw [ProbabilityMeasure.toMeasure_map,← eq,Measure.map_map (project_cont m).measurable hx,
    integral_map ((project_cont m).measurable.comp hx).aemeasurable hobs.aestronglyMeasurable]
  obtain ⟨l,r⟩ := marginals hg w.common
  apply integral_congr_ae
  filter_upwards [hc,law] with a ca la
  have ma : Measurable (w.u s.toNNReal a) :=
    (predictable_measurable w.F l.1.predictable).comp (f:=fun x : ℝ => ((s.toNNReal,a),x)) (measurable_const.prodMk measurable_id)
  have mb : Measurable (w.v s.toNNReal a) :=
    (predictable_measurable w.F r.1.predictable).comp (f:=fun x : ℝ => ((s.toNNReal,a),x)) (measurable_const.prodMk measurable_id)
  apply integral_congr_ae
  filter_upwards [unzoom hs ma ca.1 la.1 sub,unzoom hs mb ca.2 la.2.1 sub] with y h₁ h₂
  change trunc γ _ = trunc γ ((1-s)^k * ((x a).1.1.val m (spatial s*y) -
    (x a).1.2.val m (spatial s*y)))
  rw [mul_sub,h₁,h₂]

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.cover_window
#print axioms Unified.JointTransport.Rigidity.cover_window
#check @Unified.JointTransport.Rigidity.unzoom
#print axioms Unified.JointTransport.Rigidity.unzoom
#check @Unified.JointTransport.Rigidity.common_times
#print axioms Unified.JointTransport.Rigidity.common_times
#check @Unified.JointTransport.Rigidity.raw_meas
#print axioms Unified.JointTransport.Rigidity.raw_meas
#check @Unified.JointTransport.Rigidity.raw_bound
#print axioms Unified.JointTransport.Rigidity.raw_bound
#check @Unified.JointTransport.Rigidity.slice_eq
#print axioms Unified.JointTransport.Rigidity.slice_eq
