import Unified.L15Boundary.KernelWindow

/-! A coupling of the two terminal states suffices. No filtered
upper driver and no pathwise identity outside this time are used. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ

variable {i : Option Stable.Index} {α γ b t L : ℝ}
    {K : Unified.Local17.Physical.Law} {ν δ : FM}

def sumStates (x : FM × FM) : FM := x.1 + x.2

theorem sumStates_meas : Measurable sumStates := by
  have msum : Measurable (fun p : FM × FM => (sumStates p).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have one : Measurable (fun p : FM × FM => p.1.toMeasure) := measurable_fst.subtypeVal
    have two : Measurable (fun p : FM × FM => p.2.toMeasure) := measurable_snd.subtypeVal
    exact ((Measure.measurable_coe hA).comp one).add ((Measure.measurable_coe hA).comp two)
  exact msum.subtype_mk

def JointAt (K : Unified.Local17.Physical.Law) (u : ℝ≥0) (ν δ : FM) : Prop :=
  ∃ p : Measure (FM × FM), IsProbabilityMeasure p ∧ p.map Prod.fst = K u ν ∧
    p.map Prod.snd = K u δ ∧ p.map sumStates = K u (ν+δ)

def ConvolutionAt (K : Unified.Local17.Physical.Law) (u : ℝ≥0) : Prop :=
  ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
    ((K u ν).prod (K u δ)).map sumStates = K u (ν+δ)

variable {u : ℝ≥0}

theorem ConvolutionAt.joint [∀ t, IsMarkovKernel (K t)] (conv : ConvolutionAt K u)
    (nv : ν ≠ 0) (nd : δ ≠ 0) : JointAt K u ν δ := by
  refine ⟨(K u ν).prod (K u δ),inferInstance,?_,?_,conv ν δ nv nd⟩
  · rw [Measure.map_fst_prod,measure_univ,one_smul]
  · rw [Measure.map_snd_prod,measure_univ,one_smul]

theorem joint_zero [∀ t, IsMarkovKernel (K t)] (zero : K u 0 = Measure.dirac 0) (δ : FM) :
    JointAt K u 0 δ := by
  let f := fun z : FM => ((0 : FM),z)
  have mf : Measurable f := measurable_const.prodMk measurable_id
  refine ⟨(K u δ).map f,(Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr
    inferInstance,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst mf,zero]
    change (K u δ).map (fun _ => (0:FM)) = _
    rw [Measure.map_const,measure_univ,one_smul]
  · rw [Measure.map_map measurable_snd mf]
    exact Measure.map_id
  · have e : sumStates ∘ f = id := by funext z; exact zero_add z
    rw [Measure.map_map sumStates_meas mf,e,Measure.map_id,zero_add]

theorem JointAt.focus {k : ℝ} (hb : 0 < b)
    (joint : JointAt K (1-b).toNNReal ν δ) :
    ∃ p, orderedFullLaw K k b (ν+δ) ν p ∧ ∀ R : ℝ,
      p.real (agree R)ᶜ = (K (1-b).toNNReal δ).real (covered (Real.sqrt b * R)) := by
  obtain ⟨m,pr,lo,increment,upper⟩ := joint
  obtain ⟨p,law,bad⟩ := ordered_push_joint (K := K) (μ := ν + δ) (ν := ν)
    (s := b) (P := m) (X := sumStates) (U := Prod.fst) (Z := Prod.snd)
    hb k ⟨sumStates_meas,upper⟩ ⟨measurable_fst,lo⟩ (ae_of_all _ fun _ => rfl)
  refine ⟨p,law,?_⟩
  intro R
  rw [bad R,← increment,map_measureReal_apply measurable_snd (covered_meas _)] <;> rfl

theorem local_of_joint (ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (joint : ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
      JointAt (orderedKernel.{0} i hg) (1-b).toNNReal ν δ) :
    localSurvival (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b := by
  let K := orderedKernel.{0} i hg
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states (ordered_actual.{0} hg)).1
  intro R _
  have ht : 1-b ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩
  obtain ⟨C,hc,bound⟩ := kernel_window ha hg ht (Real.sqrt b * R)
  refine ⟨C * Real.sqrt 32,mul_nonneg hc.le (Real.sqrt_nonneg _),?_⟩
  intro μ ν le ne
  have add : ν + variation μ ν = μ := by
    apply Subtype.ext
    rw [add_comm]
    exact variation_add_of_order le
  have nd : variation μ ν ≠ 0 := by
    intro zero
    rw [zero,add_zero] at add
    exact ne add.symm
  have e : JointAt K (1-b).toNNReal ν (variation μ ν) := by
    by_cases nz : ν = 0
    · subst ν
      exact joint_zero (K := K) ((actual_states (ordered_actual.{0} hg)).2.2 _) _
    · exact joint ν _ nz nd
  obtain ⟨p,law,bad⟩ := e.focus (k := powerIndex (orderedAlpha i) γ) hb.1
  rw [add] at law
  obtain ⟨pr,fst,snd,ord⟩ := law
  refine ⟨p,pr,fst,snd,ord,?_⟩
  rw [bad R,mul_assoc]
  exact (bound _ nd).trans (mul_le_mul_of_nonneg_left (ordered_four_moment _) hc.le)

theorem local_of_convolution (ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (conv : ConvolutionAt (orderedKernel.{0} i hg) (1-b).toNNReal) :
    localSurvival (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b := by
  letI : ∀ t, IsMarkovKernel (orderedKernel.{0} i hg t) :=
    atStart.markov (actual_states (ordered_actual.{0} hg)).1
  exact local_of_joint ha hg hb (fun _ _ nv nd => conv.joint nv nd)

end SHEUnified.BoundaryFive
