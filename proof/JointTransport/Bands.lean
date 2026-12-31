import JointTransport.Diagonal
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
namespace Unified.JointTransport.Rigidity
open Theory06.Vague

def window (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
abbrev bandMeasure (n : ℕ) := (volume : Measure ℝ).restrict (window n)
abbrev Band (n : ℕ) := Lp ℝ 1 (bandMeasure n)
abbrev Cut (n : ℕ) := Band n × Band n

scoped instance bandSigma (n : ℕ) : MeasurableSpace (Band n) := borel _
scoped instance bandCountable (n : ℕ) : SecondCountableTopology (Band n) := by
  letI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  unfold Band
  infer_instance
scoped instance bandBorel (n : ℕ) : BorelSpace (Band n) := ⟨rfl⟩

/-- The local L¹ topology is the subspace topology of all integer-window
restrictions. A representative is chosen only for pointwise expressions. -/
abbrev Profile := {p : ∀ n, Band n // ∃ g : ℝ → ℝ, positiveL1loc g ∧
    ∀ n, ⇑(p n) =ᵐ[bandMeasure n] g}

def read (p : Profile) : ℝ → ℝ := p.property.choose
theorem read_pos (p : Profile) : positiveL1loc (read p) := p.property.choose_spec.1
theorem read_cut (p : Profile) (n : ℕ) : ⇑(p.val n) =ᵐ[bandMeasure n] read p :=
  p.property.choose_spec.2 n

abbrev Slice := (Profile × Profile) × (ℝ × ℝ)
def project (n : ℕ) (z : Slice) : Cut n := (z.1.1.val n,z.1.2.val n)
theorem project_cont (n : ℕ) : Continuous (project n) := by
  have c : Continuous (fun p : Profile => p.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  exact (c.comp (continuous_fst.comp continuous_fst)).prodMk
    (c.comp (continuous_snd.comp continuous_fst))

def trunc (γ : ℝ) (x : ℝ) : ℝ := min 1 (|x| ^ γ)
theorem trunc_bound (γ x : ℝ) : ‖trunc γ x‖ ≤ 1 := by
  have h := Real.rpow_nonneg (abs_nonneg x) γ
  rw [trunc,Real.norm_of_nonneg (le_min zero_le_one h)]
  exact min_le_left _ _

theorem trunc_cont {γ : ℝ} (hp : 0 < γ) : Continuous (trunc γ) :=
  continuous_const.min (continuous_abs.rpow_const (fun x => Or.inr hp.le))

def observable {n : ℕ} (I : Set ℝ) (γ a b : ℝ) (z : Cut n) :=
  ∫ x in I, trunc γ (a * (z.1 (b*x) - z.2 (b*x)))

theorem observable_bound {n : ℕ} {I : Set ℝ} (hi : IsCompact I) (γ a b : ℝ) (z : Cut n) :
    ‖observable I γ a b z‖ ≤ volume.real I := by
  letI : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hi.measure_lt_top⟩
  exact (norm_integral_le_of_norm_le_const (μ:=volume.restrict I) (C:=1)
    (f:=fun x => trunc γ (a * (z.1 (b*x) - z.2 (b*x)))) (ae_of_all _ fun _ => trunc_bound _ _)).trans (by simp)

theorem rescale_qmp {b : ℝ} (hb : b ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ => b*x) volume volume := by
  refine ⟨by fun_prop,?_⟩
  rw [Real.map_volume_mul_left hb]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

theorem observable_cont {n : ℕ} {I : Set ℝ} {γ a b : ℝ}
    (hi : IsCompact I) (hp : 0 < γ) (hb : b ≠ 0)
    (sub : MapsTo (fun x => b*x) I (window n)) :
    Continuous (observable (n:=n) I γ a b) := by
  letI : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hi.measure_lt_top⟩
  have qm := (rescale_qmp hb).restrict sub
  rw [continuous_iff_seqContinuous]
  intro z q hq
  refine tendsto_of_subseq_tendsto fun j hj => ?_
  have c₁ : Tendsto (fun l => (z (j l)).1) atTop (𝓝 q.1) := ((continuous_fst.tendsto q).comp hq).comp hj
  obtain ⟨u,hu,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp c₁).exists_seq_tendsto_ae
  have c₂ : Tendsto (fun l => (z (j (u l))).2) atTop (𝓝 q.2) :=
    (((continuous_snd.tendsto q).comp hq).comp hj).comp hu.tendsto_atTop
  obtain ⟨v,hv,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp c₂).exists_seq_tendsto_ae
  refine ⟨u ∘ v,?_⟩
  simp only [Function.comp_apply, observable]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro l
    have m (f : Band n) : AEMeasurable (fun x => f (b*x)) (volume.restrict I) :=
      (Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving qm
    exact ((trunc_cont hp).measurable.comp_aemeasurable
      (aemeasurable_const.mul ((m _).sub (m _)))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => ae_of_all _ fun _ => trunc_bound _ _
  · filter_upwards [qm.ae h₁,qm.ae h₂] with x hx hy
    have t := ((hx.comp hv.tendsto_atTop).sub hy).const_mul a
    exact ((trunc_cont hp).tendsto _).comp t

theorem observable_limit {n : ℕ} {I : Set ℝ} {γ a b : ℝ}
    (hi : IsCompact I) (hp : 0 < γ) (hb : b ≠ 0)
    (sub : MapsTo (fun x => b*x) I (window n))
    {Q : ℕ → ProbabilityMeasure (Cut n)} {R : ProbabilityMeasure (Cut n)}
    (lim : Tendsto Q atTop (𝓝 R)) (diag : ∀ᵐ z ∂(R : Measure (Cut n)), z.1 = z.2) :
    Tendsto (fun l => ∫ z, observable I γ a b z ∂(Q l : Measure (Cut n))) atTop (𝓝 0) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup
    (observable (n:=n) I γ a b) (observable_cont hi hp hb sub)
    (volume.real I) (observable_bound hi γ a b)
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f
  have z : (∫ w, f w ∂(R : Measure (Cut n))) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [diag] with w hw
    change observable I γ a b w = 0
    simp [observable,hw,trunc,Real.zero_rpow hp.ne']
  rw [z] at t
  exact t

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.project_cont
#print axioms Unified.JointTransport.Rigidity.project_cont
#check @Unified.JointTransport.Rigidity.observable_bound
#print axioms Unified.JointTransport.Rigidity.observable_bound
#check @Unified.JointTransport.Rigidity.observable_cont
#print axioms Unified.JointTransport.Rigidity.observable_cont
#check @Unified.JointTransport.Rigidity.observable_limit
#print axioms Unified.JointTransport.Rigidity.observable_limit
