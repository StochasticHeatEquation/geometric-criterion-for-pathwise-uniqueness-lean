import Unified.Laplace30.WindowHeat

/-! B106 author readers supply the real terminal law without using
any L11 localized estimate as an assumption. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {E : Type} [MeasurableSpace E] {ρ : Measure E} {f : Strong.Reader E}

def readLaw (ρ : Measure E) (f : Strong.Reader E) (t : ℝ≥0) : Terminal :=
  fun x => ρ.map (fun w => (f (x,w)).val t)

theorem read_value (mf : Measurable f) (t : ℝ≥0) {g : ℝ → ℝ} {M : ℝ}
    (hg : Test g M) (x : State) :
    value (readLaw ρ f t) g x = ∫ w, exp (-obs g ((f (x,w)).val t)) ∂ρ := by
  have me : Measurable (fun w => (f (x,w)).val t) :=
    (measurable_pi_apply t).comp (measurable_subtype_coe.comp
      (mf.comp measurable_prodMk_left))
  have mp : Measurable (payoff g) := hg.obs_meas.neg.exp
  exact integral_map me.aemeasurable mp.aestronglyMeasurable

variable {γ : ℝ} {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]

theorem white_read_family (W : WhiteNoise P F) (B : Strong.Fixed 2)
    (ok : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {f : Strong.Reader WhiteData}
    (h : Strong.RepresentsFamily (WhiteLaw.{0} B.regular γ) ρ K f) (t : ℝ≥0) :
    SchemeTerminal.{u} (ofFixed B) γ t (readLaw ρ f t) := by
  intro μ
  obtain ⟨X,a,hx,_⟩ := all_starts_B106 (.white W) (ofFixed B) ok μ
  obtain ⟨mp,hp⟩ := Strong.white_original (b := B) hx h
  exact ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,.white W,X,a,hx,
    (reader_marginal (μ := μ) (X := X) h.measurable mp hp t).symm⟩

theorem marked_read_family {δ : Stable.Index} (N : Stable.MarkedPRM δ P F)
    (B : Strong.Fixed δ.val) (ok : RootAux.Admissible δ.val γ)
    {ρ : Measure MarkedData} {K : Strong.Laws MarkedData} [IsMarkovKernel K]
    {f : Strong.Reader MarkedData}
    (h : Strong.RepresentsFamily (MarkedLaw.{0} (α:=δ) B.regular γ) ρ K f) (t : ℝ≥0) :
    SchemeTerminal.{u} (ofFixed B) γ t (readLaw ρ f t) := by
  intro μ
  obtain ⟨X,a,hx,_⟩ := all_starts_B106 (.marked N) (ofFixed B) ok μ
  obtain ⟨mp,hp⟩ := Strong.marked_original_map (b := B) hx h
  exact ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,.marked N,X,a,hx,
    (reader_marginal (μ := μ) (X := X) h.measurable mp hp t).symm⟩

end Unified.Laplace30
