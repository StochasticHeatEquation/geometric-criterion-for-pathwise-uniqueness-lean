import Actual.Increments
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

abbrev Sample := ℝ≥0 → ℝ → ℝ≥0
abbrev ProductLp := ∀ n : ℕ, Lp ℝ 1 (Clock.spaceTime n) × Lp ℝ 2 (Clock.spaceTime n)

def value (g : Sample) (z : Plane) : ℝ := g z.1.toNNReal z.2

structure Valid (g : Sample) : Prop where
  borel : Measurable fun z : Plane => g z.1.toNNReal z.2
  one : ∀ n : ℕ, MemLp (value g) 1 (Clock.spaceTime n)
  two : ∀ n : ℕ, MemLp (value g) 2 (Clock.spaceTime n)

def embed {g : Sample} (h : Valid g) : ProductLp :=
  fun n => ((h.one n).toLp _,(h.two n).toLp _)

/-- The nonnegative cone with the topology of convergence of both norms
on each integer strip. The two factors must come from the same function. -/
def Space := {e : ProductLp // ∃ g : Sample, ∃ h : Valid g, embed h = e}

instance spaceMetric : MetricSpace Space := by
  exact MetricSpace.induced (fun e : Space => e.val) (fun _ _ h => Subtype.ext h)
    (TopologicalSpace.metrizableSpaceMetric ProductLp)

instance spaceCountable : SecondCountableTopology Space := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (Clock.spaceTime n) := by unfold Clock.spaceTime; infer_instance
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 1 (Clock.spaceTime n)) := Lp.SecondCountableTopology
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 2 (Clock.spaceTime n)) := Lp.SecondCountableTopology
  have : SecondCountableTopology ProductLp := by unfold ProductLp; infer_instance
  have he : Topology.IsInducing (fun e : Space => (e.val : ProductLp)) := ⟨rfl⟩
  exact he.secondCountableTopology

instance spaceMeas : MeasurableSpace Space := borel Space
instance spaceBorel : BorelSpace Space := ⟨rfl⟩

def read (e : Space) : Sample := e.property.choose

theorem valid (e : Space) : Valid (read e) := e.property.choose_spec.choose

theorem stored (e : Space) : embed (valid e) = e.val := e.property.choose_spec.choose_spec

theorem first (e : Space) (n : ℕ) :
    ((e.val n).1 : Plane → ℝ) =ᵐ[Clock.spaceTime n] value (read e) := by
  rw [← stored e]
  exact ((valid e).one n).coeFn_toLp

theorem next (e : Space) (n : ℕ) :
    ((e.val n).2 : Plane → ℝ) =ᵐ[Clock.spaceTime n] value (read e) := by
  rw [← stored e]
  exact ((valid e).two n).coeFn_toLp

theorem coord_cont (n : ℕ) : Continuous fun e : Space => e.val n :=
  (continuous_apply n).comp (show Continuous (fun e : Space => (e.val : ProductLp)) from (show Topology.IsInducing (fun e : Space => (e.val : ProductLp)) from ⟨rfl⟩).continuous)

theorem norm_tends {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : Space → Lp ℝ p (Clock.spaceTime n)}
    (hc : Continuous u) (he : ∀ e, (u e : Plane → ℝ) =ᵐ[Clock.spaceTime n] value (read e))
    (e : Space) {ν : Measure Plane} (hm : ν ≤ Clock.spaceTime n) :
    Tendsto (fun z => eLpNorm (value (read z) - value (read e)) p ν) (𝓝 e) (𝓝 0) := by
  have hl : Tendsto (fun z => ‖u z - u e‖ₑ) (𝓝 e) (𝓝 0) := by
    simpa using ((hc.tendsto e).sub (tendsto_const_nhds (x:=u e))).eNorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => zero_le) (fun z => ?_)
  rw [Lp.eNorm_def,eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((he z).sub (he e)))]
  exact eLpNorm_mono_measure _ hm

theorem sub_strip {t : ℝ} {n : ℕ} (h : t ≤ (n:ℝ)) :
    boxMeasure t ≤ Clock.spaceTime n :=
  Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (by simpa using h)) le_rfl) le_rfl

theorem norm_sq {f : Plane → ℝ} {ν : Measure Plane} (hf : AEStronglyMeasurable f ν) :
    (∫⁻ z, ‖f z‖ₑ^2 ∂ν) = (eLpNorm f 2 ν)^2 := by
  simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p:=2) (by norm_num) hf).symm

theorem coords : Coords read := by
  refine ⟨⟨?_,?_⟩,fun e => (valid e).borel,?_,?_⟩
  · intro e t _
    obtain ⟨n,hn⟩ := exists_nat_ge t
    exact (memLp_one_iff_integrable.mp ((valid e).one n)).mono_measure (sub_strip hn)
  · intro e t _
    obtain ⟨n,hn⟩ := exists_nat_ge t
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (norm_tends (coord_cont n).fst (fun z => first z n) e (sub_strip hn))
    have hm (z : Space) := (((valid z).one n).sub ((valid e).one n)).mono_measure (sub_strip hn)
    simp only [Function.comp_def,ENNReal.toReal_zero] at ht
    refine ht.congr' (.of_forall fun z => ?_)
    rw [eLpNorm_one_eq_lintegral_eNorm (hm z).aestronglyMeasurable,← integral_norm_eq_lintegral_eNorm (hm z).aestronglyMeasurable]
    rfl
  · intro e T
    obtain ⟨n,hn⟩ := exists_nat_ge (T:ℝ)
    have hm : MemLp (value (read e)) 2 (Clock.spaceTime T) :=
      ((valid e).two n).mono_measure (sub_strip hn)
    change (∫⁻ z, ‖value (read e) z‖ₑ^2 ∂Clock.spaceTime T) < ∞
    rw [norm_sq hm.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hm.eLpNorm_lt_top
  · intro e T
    obtain ⟨n,hn⟩ := exists_nat_ge (T:ℝ)
    have ht := ENNReal.Tendsto.pow (n:=2) (norm_tends (coord_cont n).snd (fun z => next z n) e (sub_strip hn))
    rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at ht
    exact ht.congr' (.of_forall fun z =>
      (norm_sq ((((valid z).two n).sub ((valid e).two n)).mono_measure (sub_strip hn)).aestronglyMeasurable).symm)

end SHEClosed.Actual.PathSpace
