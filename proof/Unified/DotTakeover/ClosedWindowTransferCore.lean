import Unified.RegularTranslate
import SHEUnified.R2B.TerminalMeasureLimit
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/- Exact compact-uniform closed-window transfer; analytic core only. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace Unified.DotTakeover.ClosedWindow
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace
abbrev State := FiniteMeasure ℝ

theorem heat_fixed_center (u x : ℝ) (hu : 0 < u) :
    Continuous (fun μ : State => HeatStart.evolve μ u x) := by
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun y => heatKernel u (x-y))
    ((continuous_heatKernel hu).comp (continuous_const.sub continuous_id))
    (heatKernel u 0) (fun y => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]; exact heatKernel_le_at_zero hu _)
  exact FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f

theorem heat_space_lip {u : ℝ} (hu : 0 < u) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (μ : State) (x z : ℝ),
      |HeatStart.evolve μ u x - HeatStart.evolve μ u z| ≤ C * |x-z| * (μ.mass : ℝ) := by
  obtain ⟨C,hC,h⟩ := Regular.heat_lip hu (le_refl u)
  refine ⟨C,hC,fun μ x z => ?_⟩
  rw [HeatStart.evolve,HeatStart.evolve,← integral_sub (HeatStart.slice_integrable μ hu x)
    (HeatStart.slice_integrable μ hu z),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : ℝ, C * |x-z| ∂μ.toMeasure :=
      integral_mono ((HeatStart.slice_integrable μ hu x).sub (HeatStart.slice_integrable μ hu z)).norm
        (integrable_const _) (fun y => by
          rw [Real.norm_eq_abs,Pi.sub_apply]
          simpa only [sub_sub_sub_cancel_right] using h u ⟨le_rfl,le_rfl⟩ (x-y) (z-y))
    _ = _ := by rw [integral_const,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,smul_eq_mul,mul_comm]

theorem heat_joint {u : ℝ} (hu : 0 < u) :
    Continuous (fun p : ℝ × State => HeatStart.evolve p.2 u p.1) := by
  obtain ⟨C,hC,h⟩ := heat_space_lip hu
  apply continuous_iff_continuousAt.mpr
  intro p
  have hfix : Tendsto (fun q : ℝ × State => HeatStart.evolve q.2 u p.1) (𝓝 p)
      (𝓝 (HeatStart.evolve p.2 u p.1)) := ((heat_fixed_center u p.1 hu).comp continuous_snd).continuousAt
  have hz : Tendsto (fun q : ℝ × State => C * |q.1-p.1| * (q.2.mass : ℝ)) (𝓝 p) (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ × State => |q.1-p.1|) (𝓝 p) (𝓝 0) := by
      have he : Tendsto (fun q : ℝ × State => q.1-p.1) (𝓝 p) (𝓝 (p.1-p.1)) :=
        continuousAt_fst.sub (tendsto_const_nhds (x:=p.1))
      simpa using he.abs
    have h2 : Tendsto (fun q : ℝ × State => (q.2.mass : ℝ)) (𝓝 p) (𝓝 (p.2.mass : ℝ)) :=
      ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).comp continuous_snd).continuousAt
    simpa using (h1.const_mul C).mul h2
  have hd : Tendsto (fun q : ℝ × State => HeatStart.evolve q.2 u q.1 - HeatStart.evolve q.2 u p.1)
      (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun q : ℝ × State => by
      rw [Real.norm_eq_abs]; exact h q.2 q.1 p.1) hz
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa only [Pi.add_apply,sub_add_cancel,zero_add] using hd.add hfix

def read (u k : ℝ) (p : ℝ × State) := u^(-k) * HeatStart.evolve p.2 u p.1

theorem read_cont {u : ℝ} (hu : 0 < u) (k : ℝ) : Continuous (read u k) :=
  continuous_const.mul (heat_joint hu)

def chance (u k x : ℝ) (J : Set ℝ) (Q : ProbabilityMeasure State) : ℝ≥0∞ :=
  (Q : Measure State) {η | read u k (x,η) ∈ J}

theorem moving_closed_limsup {u k : ℝ} (hu : 0 < u) {J : Set ℝ} (hJ : IsClosed J)
    {x : ℝ} {xn : ℕ → ℝ} {Q : ProbabilityMeasure State} {Qn : ℕ → ProbabilityMeasure State}
    (hx : Tendsto xn atTop (𝓝 x)) (hQ : Tendsto Qn atTop (𝓝 Q)) :
    limsup (fun n => chance u k (xn n) J (Qn n)) atTop ≤ chance u k x J Q := by
  have h : Tendsto (fun n => (diracProba (xn n)).prod (Qn n)) atTop (𝓝 ((diracProba x).prod Q)) :=
    (ProbabilityMeasure.continuous_prod (α:=ℝ) (β:=State)).continuousAt.tendsto.comp
    (((continuous_diracProba.tendsto x).comp hx).prodMk_nhds hQ)
  have hm : Continuous (read u k) := read_cont hu k
  have H := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (hJ.preimage hm)
  have eq (a : ℝ) (L : ProbabilityMeasure State) :
      ((diracProba a).prod L : Measure (ℝ × State)) ((read u k) ⁻¹' J) = chance u k a J L := by
    change ((Measure.dirac a).prod (L : Measure State)) ((read u k) ⁻¹' J) = _
    rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left (hJ.measurableSet.preimage hm.measurable)]
    rfl
  simpa only [eq] using H

theorem compact_uniform_limsup {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    (K : Set A) (hK : IsCompact K) (p : ℕ → A → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ (n : ℕ → ℕ), StrictMono n → ∀ (z : ℕ → A), (∀ i, z i ∈ K) →
      ∀ a ∈ K, Tendsto z atTop (𝓝 a) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        limsup (fun i => p (n (φ i)) (z (φ i))) atTop ≤ C) :
    limsup (fun n => ⨆ a ∈ K, p n a) atTop ≤ C := by
  by_contra! hbad
  obtain ⟨b,hb,hl⟩ := exists_between hbad
  obtain ⟨n,hn,hn'⟩ := extraction_of_frequently_atTop (frequently_lt_of_lt_limsup (h:=hl))
  have hpick (i : ℕ) : ∃ a ∈ K, b < p (n i) a := by
    by_contra! hnone
    exact (not_le_of_gt (hn' i)) (iSup_le fun a => iSup_le (hnone a))
  choose z hz hzb using hpick
  obtain ⟨a,ha,ψ,hψ,hzlim⟩ := hK.isSeqCompact hz
  obtain ⟨φ,hφ,hle⟩ := h (n ∘ ψ) (hn.comp hψ) (z ∘ ψ) (fun i => hz (ψ i)) a ha hzlim
  have hlow : b ≤ limsup (fun i => p ((n ∘ ψ) (φ i)) ((z ∘ ψ) (φ i))) atTop :=
    le_limsup_of_le (h:=fun _ h' => by
      obtain ⟨i,hi⟩ := h'.exists
      exact (hzb (ψ (φ i))).le.trans hi)
  exact (not_le_of_gt hb) (hlow.trans hle)

end Unified.DotTakeover.ClosedWindow
#print axioms Unified.DotTakeover.ClosedWindow.heat_joint
#print axioms Unified.DotTakeover.ClosedWindow.moving_closed_limsup
#print axioms Unified.DotTakeover.ClosedWindow.compact_uniform_limsup
