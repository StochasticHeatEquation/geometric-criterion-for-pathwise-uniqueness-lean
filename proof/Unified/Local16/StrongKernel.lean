import Unified.Local16.StrongBorel
import Mathlib.Probability.Kernel.Composition.MeasureComp

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance kernel_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]

/-- A shift of the same path, including time zero on the shifted axis. -/
def tail (r : ℝ≥0) (x : Cad) : Cad := by
  refine ⟨fun t => x.val (r+t),⟨?_,?_⟩⟩
  · intro t
    refine (x.property.isRightContinuous (r+t)).tendsto.comp
      (show Tendsto (r + ·) (𝓝[>] t) (𝓝[>] (r+t)) from ?_)
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((show Continuous (fun x : ℝ≥0 => r + x) from continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (show t < s from hs) r
  · intro t
    obtain ⟨l,hl⟩ := x.property.tendsto_nhdsLT (r+t)
    refine ⟨l,hl.comp (show Tendsto (r + ·) (𝓝[<] t) (𝓝[<] (r+t)) from ?_)⟩
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((show Continuous (fun x : ℝ≥0 => r + x) from continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (show s < t from hs) r

theorem meas_tail (r : ℝ≥0) : Measurable (tail r) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro t
  exact (measurable_pi_apply (r+t)).comp measurable_subtypeVal

omit [StandardBorelSpace E] in
theorem graph_dirac {L : Measure (E × Cad)} [IsProbabilityMeasure L]
    {g : E → Cad} (hg : Measurable g) (hs : ∀ᵐ z ∂L, g z.1 = z.2) :
    ∀ᵐ a ∂L.fst, ∃ p, L.condKernel a = Measure.dirac p := by
  have h : L = L.fst ⊗ₘ Kernel.deterministic g hg := by
    rw [Measure.compProd_deterministic,Measure.fst,
      Measure.map_map (show Measurable (fun a => (a,g a)) from measurable_id.prodMk hg) measurable_fst]
    exact (Measure.map_congr (show (fun z : E × Cad => (z.1,g z.1)) =ᵐ[L] id from
      hs.mono fun z hz => Prod.ext rfl hz) |>.trans Measure.map_id).symm
  filter_upwards [eq_condKernel_of_measure_eq_compProd _ h] with a ha
  exact ⟨g a,ha.symm⟩

/-- For the path-first kernels of the fixed-coefficient law theorem. -/
def flipped (A : Kernel State (Cad × E)) : Laws E := A.map Prod.swap

instance flipped_markov (A : Kernel State (Cad × E)) [IsMarkovKernel A] :
    IsMarkovKernel (flipped A) := Kernel.IsMarkovKernel.map A measurable_swap

omit [StandardBorelSpace E] in
theorem flipped_apply (A : Kernel State (Cad × E)) (μ : State) :
    flipped A μ = (A μ).map Prod.swap := Kernel.map_apply A measurable_swap μ

theorem select_of_graph (A : Kernel State (Cad × E)) [IsMarkovKernel A]
    (h : ∀ μ, ∃ g : E → Cad, Measurable g ∧ ∀ᵐ z ∂A μ, g z.2 = z.1) :
    ∃ f : Reader E, Measurable f ∧ Carries (flipped A) f := by
  refine select (flipped A) fun μ => ?_
  obtain ⟨g,hg,hs⟩ := h μ
  apply graph_dirac hg
  rw [flipped_apply]
  exact (ae_map_iff (p:=fun z => g z.1 = z.2) measurable_swap.aemeasurable
    (measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd)).mpr hs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {K : Laws E} [IsMarkovKernel K] {f : Reader E} {N : Ω → E} {X : Ω → Cad}

/-- The precise disintegration step still needed at deterministic restarts
is that almost every conditional coordinate pair has a weak realization.
In particular no identity in distribution with the representing kernel
is assumed in this proposition. -/
def WeakAfter [Nonempty E] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Cad) (N : Ω → E)
    (r : ℝ≥0) (Weak : State → Measure (E × Cad) → Prop) : Prop :=
  let J := P.map (fun ω => ((X ω).val r,N ω,tail r (X ω)))
  ∀ᵐ ν ∂J.fst, Weak ν (J.condKernel ν)

theorem restart_of_weak [Nonempty E] (hf : Measurable f) (hs : Carries K f)
    (r : ℝ≥0) (hx : Measurable X) (hn : AEMeasurable N P)
    {Weak : State → Measure (E × Cad) → Prop}
    (hu : ∀ ν L, Weak ν L → L = K ν) (h : WeakAfter P X N r Weak) :
    ∀ᵐ ω ∂P, ∀ t, (X ω).val (r+t) = (f ((X ω).val r,N ω)).val t := by
  have he := (measurable_pi_apply r).comp (measurable_subtypeVal.comp hx)
  exact restart hf hs r (tail:=tail r ∘ X) (ae_of_all _ fun _ _ => rfl)
    (he.aemeasurable.prodMk (hn.prodMk ((meas_tail r).comp hx).aemeasurable)) Weak hu h

theorem restart_input [Nonempty E] (hf : Measurable f) (hs : Carries K f)
    (r : ℝ≥0) {μ : State} {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hN : AEMeasurable N P) (hl : P.map N = ρ)
    (hx : Measurable X) (hX : P.map (fun ω => (N ω,X ω)) = K μ)
    {Y : Ω → E} (hy : AEMeasurable Y P)
    {g : E → E} (hg : Measurable g) (he : Y =ᵐ[P] g ∘ N)
    {Weak : State → Measure (E × Cad) → Prop}
    (hu : ∀ ν L, Weak ν L → L = K ν) (h : WeakAfter P X Y r Weak) :
    ∀ᵐ a ∂ρ, tail r (f (μ,a)) = f ((f (μ,a)).val r,g a) := by
  have hm : Measurable (fun a => f (μ,a)) := hf.comp measurable_prodMk_left
  have mt := (measurable_pi_apply r).comp (measurable_subtypeVal.comp hm)
  have hm' := measurableSet_eq_fun ((meas_tail r).comp hm) (hf.comp (mt.prodMk hg))
  rw [← hl]
  refine (ae_map_iff hN hm').mpr ?_
  filter_upwards [restart_of_weak hf hs r hx hy hu h,
    realizes hs (hN.prodMk hx.aemeasurable) hX,he] with w hw hx' he'
  change tail r (f (μ,N w)) = f ((f (μ,N w)).val r,g (N w))
  change Y w = g (N w) at he'
  rw [hx',← he']
  exact Subtype.ext (funext hw)

end Unified.Local16.Strong
