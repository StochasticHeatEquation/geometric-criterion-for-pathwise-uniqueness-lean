import Unified.Local16.StrongProjection
import Unified.Local16.StrongProbesActual
import Unified.Local16.StrongShiftActual

/- Uniform estimates on all positive-probability initial events determine
the conditional solution without ever conditioning the original equation
on an event of probability zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance EventsActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot SheTheorem
open Shift (conditioned conditioned_map)
open G23.JointLaw (path path_meas path_agrees)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {E : Type*} [MeasurableSpace E] {ρ : Measure E} {f : Reader E}
    {a γ : ℝ} {b : Fixed a} {ξ : Ω → State} {N A : Ω → E} {X : Ω → Cad}
    {T : ℝ≥0}

def OnEvents (P : Measure Ω) (F : Filtration ℝ≥0 m) (ξ : Ω → State) (N : Ω → E)
    (X : Ω → Cad) (b : Fixed a) (γ : ℝ) (ρ : Measure E) (f : Reader E) : Prop :=
  ∀ (B : Set Ω) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0),
    Comparison (conditioned hB hp) (fun w => ξ w.val) (fun w => N w.val)
      (fun w => X w.val) b γ ρ f

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem OnEvents.law (he : OnEvents P F ξ N X b γ ρ f) (hn : Measurable N) : P.map N = ρ := by
  have h := (he univ MeasurableSet.univ (by simp)).1
  rw [conditioned_map _ _ hn,ProbabilityTheory.cond] at h
  simpa using h

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem OnEvents.estimate (he : OnEvents P F ξ N X b γ ρ f) (hf : Measurable f)
    (hξ : Measurable[F 0] ξ) (hn : Measurable N) (hx : Measurable X)
    (s : Schedule b γ T) (μ : State) (S : Set State) (hs : MeasurableSet S) :
    (∫⁻ w in ξ ⁻¹' S, readCost T (X w) (f (μ,N w)) ∂P) ≤
      ∫⁻ w in ξ ⁻¹' S, Price s μ (ξ w) ∂P := by
  let B := ξ ⁻¹' S
  have hb : MeasurableSet[F 0] B := hξ hs
  by_cases hp : P B = 0
  · rw [show P.restrict (ξ ⁻¹' S) = 0 from Measure.restrict_eq_zero.mpr hp]
    simp
  have h := (he B hb hp).2 T s μ
  have h1 := conditioned_integral (cost_meas hx hn hf T μ) hb hp
  have h2 := conditioned_integral ((price_meas s μ).comp (hξ.mono (F.le 0) le_rfl)) hb hp
  simp only [Function.comp_def] at h1 h2
  rw [h1,h2] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top P B))
    (ENNReal.inv_ne_top.mpr hp)).mp h

variable [StandardBorelSpace E] [Nonempty E]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem after_events (ha : 0 < a) (ha' : a ≤ 2)
    (hf : Measurable f) (hx : Measurable X) (hn : Measurable N) (r : ℝ≥0)
    (hξ : Measurable[F 0] ξ) (hi : ∀ᵐ w ∂P, (X w).val r = ξ w)
    (he : N =ᵐ[P] A)
    (hc : let J := cutLaw P X A r
          ∀ᵐ ν ∂J.fst, (J.condKernel ν).fst = P.map A)
    (hd : ∀ T, ∀ s : Schedule b γ T, ∀ ν μ,
      (∫⁻ a, readCost T (f (μ,a)) (f (ν,a)) ∂ρ) ≤ Price s μ ν)
    (hr : OnEvents P F ξ N (tail r ∘ X) b γ ρ f)
    {Weak : State → Measure (E × Cad) → Prop}
    (hw : ∀ ν, Weak ν (ρ.map fun a => (a,f (ν,a)))) :
    WeakAfter P X A r Weak := by
  have hm := hξ.mono (F.le 0) le_rfl
  have ht := (meas_tail r).comp hx
  have hh : Measurable (fun w => (ξ w,N w,tail r (X w))) := hm.prodMk (hn.prodMk ht)
  have hJ : cutLaw P X A r = P.map (fun w => (ξ w,N w,tail r (X w))) := by
    apply Measure.map_congr
    filter_upwards [hi,he] with w h k using Prod.ext h (Prod.ext k.symm rfl)
  have hA : P.map A = ρ := (Measure.map_congr he).symm.trans (hr.law hn)
  refine weak_after_of_graph X A r hw
    (diffuse_graph (J:=cutLaw P X A r) b γ ha ha' hf
      (hc.mono fun _ h => h.trans hA) hd ?_)
  intro T s μ S hS
  have hm' := cost_meas (X:=Prod.snd) (N:=Prod.fst)
    (measurable_snd (α:=E) (β:=Cad)) measurable_fst hf T μ
  have hf' : (cutLaw P X A r).fst = P.map ξ := by
    rw [hJ,Measure.fst,Measure.map_map measurable_fst hh]
    rfl
  rw [hf',hJ]
  change (∫⁻ z in S ×ˢ univ, ((fun w : E × Cad => readCost T w.2 (f (μ,w.1))) ∘ Prod.snd) z
      ∂P.map (fun w => (ξ w,N w,tail r (X w)))) ≤ _
  rw [setLIntegral_map (hS.prod MeasurableSet.univ)
    (hm'.comp measurable_snd) hh,setLIntegral_map hS (price_meas s μ) hm]
  have eq : (fun w => (ξ w,N w,tail r (X w))) ⁻¹' (S ×ˢ univ) = ξ ⁻¹' S := by
    ext; simp
  rw [eq]
  exact hr.estimate hf hξ hn ht s μ S hS

end Unified.Local16.Strong

#check @Unified.Local16.Strong.OnEvents.law
#print axioms Unified.Local16.Strong.OnEvents.law
#check @Unified.Local16.Strong.OnEvents.estimate
#print axioms Unified.Local16.Strong.OnEvents.estimate
#check @Unified.Local16.Strong.after_events
#print axioms Unified.Local16.Strong.after_events
