import Unified.Local16.StrongKernel
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/- Identification of a conditional law using comparisons on ordinary events.
The deterministic comparisons are made only at countably many states chosen
in the image of the initial heat operator. The initial law may be diffuse. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance atomless_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {J : Measure (State × E × Cad)} [IsFiniteMeasure J] {ρ : Measure E}
    {f : Reader E}

theorem conditional_estimate {p : E × Cad → ℝ≥0∞} (hp : Measurable p)
    {g : State → ℝ≥0∞}
    (he : ∀ S : Set State, MeasurableSet S →
      (∫⁻ z in S ×ˢ univ, p z.2 ∂J) ≤ ∫⁻ ν in S, g ν ∂J.fst) :
    ∀ᵐ ν ∂J.fst, (∫⁻ z, p z ∂J.condKernel ν) ≤ g ν := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (hp.lintegral_kernel (κ:=J.condKernel))
  intro S hS _
  have h := Measure.setLIntegral_compProd (μ:=J.fst) (κ:=J.condKernel)
      (hp.comp (measurable_snd (α:=State))) hS MeasurableSet.univ
  simp only [Measure.disintegrate,Measure.restrict_univ,Function.comp_apply] at h
  exact h.symm.le.trans (he S hS)

variable {d : Cad → Cad → ℝ≥0∞} {H : Type*} [MetricSpace H]
    [SecondCountableTopology H] {init : State → H} {C : ℝ≥0∞}

/-- The two bounds compare to deterministic starts on the same input.
The first is integrated over arbitrary events of the current state.
The second concerns two ordinary deterministic starts. -/
theorem conditional_cost_zero (hf : Measurable f)
    (hn : ∀ᵐ ν ∂J.fst, (J.condKernel ν).fst = ρ)
    (hd : Measurable (Function.uncurry d))
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (hc : C ≠ ∞)
    (hr : ∀ μ, ∀ S : Set State, MeasurableSet S →
      (∫⁻ z in S ×ˢ univ, d z.2.2 (f (μ,z.2.1)) ∂J) ≤
        ∫⁻ ν in S, C * edist (init ν) (init μ) ∂J.fst)
    (hh : ∀ ν μ, (∫⁻ a, d (f (μ,a)) (f (ν,a)) ∂ρ) ≤ C * edist (init ν) (init μ)) :
    ∀ᵐ ν ∂J.fst, ∀ᵐ z ∂J.condKernel ν, d z.2 (f (ν,z.1)) = 0 := by
  letI : Nonempty (range init) := ⟨⟨init 0,0,rfl⟩⟩
  let U := denseSeq (range init)
  let μ (i : ℕ) : State := (U i).property.choose
  have hu (i : ℕ) : init (μ i) = (U i).val := (U i).property.choose_spec
  have hm (ν : State) : Measurable (fun a => f (ν,a)) := hf.comp measurable_prodMk_left
  let D (ν : State) (z : E × Cad) := d z.2 (f (ν,z.1))
  have md (ν) : Measurable (D ν) :=
    hd.comp (measurable_snd.prodMk ((hm ν).comp measurable_fst))
  have hA (i : ℕ) : ∀ᵐ ν ∂J.fst, (∫⁻ z, D (μ i) z ∂J.condKernel ν) ≤
      C * edist (init ν) (init (μ i)) :=
    conditional_estimate (md _) (hr _)
  filter_upwards [ae_all_iff.mpr hA,hn] with ν hν hL
  let L := J.condKernel ν
  let x := ∫⁻ z, D ν z ∂L
  let b (u : range init) := C * edist (init ν) u.val
  have hb : Continuous b :=
    (continuous_const (y:=C)).ennreal_mul (continuous_const.edist continuous_subtype_val)
      (fun _ => Or.inr (edist_ne_top _ _)) (fun _ => Or.inr hc)
  have le (i : ℕ) : x ≤ b (U i) + b (U i) := by
    let q (a : E) := d (f (μ i,a)) (f (ν,a))
    have hq : Measurable q := hd.comp ((hm (μ i)).prodMk (hm ν))
    have h2 : (∫⁻ z, q z.1 ∂L) ≤ C * edist (init ν) (init (μ i)) := by
      rw [← lintegral_map hq measurable_fst,← Measure.fst,show L.fst = ρ from hL]
      exact hh ν (μ i)
    have hle : x ≤ ∫⁻ z, D (μ i) z + q z.1 ∂L :=
      lintegral_mono fun z => ht z.2 (f (μ i,z.1)) (f (ν,z.1))
    unfold b
    rw [← hu i]
    rw [lintegral_add_left (md _)] at hle
    exact hle.trans (add_le_add (hν i) h2)
  have hbound : ∀ u : range init, x ≤ b u + b u := fun u =>
    (denseRange_denseSeq (range init)).induction_on u
      (isClosed_le continuous_const (hb.add hb)) le
  have hz := hbound ⟨init ν,ν,rfl⟩
  have h0 : x = 0 := nonpos_iff_eq_zero.mp (by simpa [b] using hz)
  exact (lintegral_eq_zero_iff (md ν)).mp h0

/-- These comparisons determine the conditional *joint* law, not only
the trajectory marginal, and work simultaneously at all observation times. -/
theorem conditional_graph (hf : Measurable f)
    (hn : ∀ᵐ ν ∂J.fst, (J.condKernel ν).fst = ρ)
    {D : ℕ → Cad → Cad → ℝ≥0∞}
    (hs : ∀ x y, (∀ n, D n x y = 0) → x = y)
    (hz : ∀ n, ∀ᵐ ν ∂J.fst, ∀ᵐ z ∂J.condKernel ν, D n z.2 (f (ν,z.1)) = 0) :
    ∀ᵐ ν ∂J.fst, J.condKernel ν = ρ.map (fun a => (a,f (ν,a))) := by
  filter_upwards [ae_all_iff.mpr hz,hn] with ν hν hm
  have h : Measurable (fun a => (a,f (ν,a))) :=
    measurable_id.prodMk (hf.comp measurable_prodMk_left)
  rw [← hm,Measure.fst,Measure.map_map h measurable_fst]
  refine (Measure.map_id (μ:=J.condKernel ν)).symm.trans (Measure.map_congr ?_)
  filter_upwards [ae_all_iff.mpr hν] with z hz' using Prod.ext rfl (hs _ _ hz')

/-- No requirement on the mass of any singleton of J.fst. -/
theorem weak_after_of_graph {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → Cad) (N : Ω → E) (r : ℝ≥0)
    {Weak : State → Measure (E × Cad) → Prop}
    (hw : ∀ ν, Weak ν (ρ.map fun a => (a,f (ν,a))))
    (hg : let L := P.map (fun w => ((X w).val r,N w,tail r (X w)))
          ∀ᵐ ν ∂L.fst, L.condKernel ν = ρ.map (fun a => (a,f (ν,a)))) :
    WeakAfter P X N r Weak := by
  unfold WeakAfter
  dsimp only at hg ⊢
  filter_upwards [hg] with ν he
  rw [he]
  exact hw ν

end Unified.Local16.Strong

#check @Unified.Local16.Strong.conditional_estimate
#print axioms Unified.Local16.Strong.conditional_estimate
#check @Unified.Local16.Strong.conditional_cost_zero
#print axioms Unified.Local16.Strong.conditional_cost_zero
#check @Unified.Local16.Strong.conditional_graph
#print axioms Unified.Local16.Strong.conditional_graph
#check @Unified.Local16.Strong.weak_after_of_graph
#print axioms Unified.Local16.Strong.weak_after_of_graph
