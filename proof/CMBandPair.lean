import CMHalfComp
import CMThin

/-! Only the ordinary band moments occur in this hypothesis. They
are evaluated against the deterministic reference intensity, without
sampling at any arrival time. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified.Theory09
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {h s t : ℝ≥0} {B : Window a}
    {f : Ω × Point → ℝ}

open Unified.Local17.Zoom.Jump (markUnit)
variable {q R : ℝ} {x : ℝ}

def bandInput (B : Window a) (P : Measure Ω) (F : Filtration ℝ≥0 m) (s : ℝ≥0)
    (E : Set Ω) (f : Ω × Point → ℝ) (q m₀ M₀ : ℝ) : Prop :=
  IntegrableOn f (univ ×ˢ B.carrier) (P.prod (intensity a)) ∧
  IntegrableOn (powerField f q) (univ ×ˢ B.carrier) (P.prod (intensity a)) ∧
  ∀ᵐ ω ∂P, ω ∈ E →
    (intensity a).real B.carrier * m₀ ≤ P[bandMean B f | F s] ω ∧
    P[bandMean B (powerField f q) | F s] ω ≤ (intensity a).real B.carrier * M₀

theorem clip_int (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (i : IntegrableOn f (univ ×ˢ (actualBand a s hh x hc).carrier)
      (P.prod (intensity a))) :
    Integrable (clip (a:=a) s hh x hc f) (P.prod (intensity a)) := by
  let J := {p : Ω × Point | p.2 ∈ (actualBand a s hh x hc).carrier ∧
    rank a c (p.2.2.2/markUnit a h) < 1/2}
  have mJ : MeasurableSet J :=
    (measurable_snd (actualBand a s hh x hc).measurable).inter (measurableSet_lt
      ((rank_meas a c).comp (measurable_snd.snd.snd.div_const _)) measurable_const)
  have hJ : J ⊆ univ ×ˢ (actualBand a s hh x hc).carrier :=
    fun v e => ⟨mem_univ _,e.1⟩
  convert (i.mono_set hJ).integrable_indicator mJ using 1
  funext p
  by_cases h' : p ∈ J
  · rw [indicator_of_mem h']; exact ite_eq_left h'
  · rw [indicator_of_notMem h']; exact ite_eq_right h'

theorem band_pair (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mf : Measurable f) (hf : ∀ p, 0 ≤ f p) (hq : 1 < q) (hR : 0 < R)
    (he : ∀ ω p, f (ω,swapAt a h c p) = f (ω,p))
    (hp : MarkedPredictable F (clip (a:=a) s hh x hc f))
    {m₀ M₀ : ℝ}
    (hsmall : R*(rate a c)^2 + R^(1-q)*(rate a c*M₀/2) ≤ (rate a c*m₀/2)/2)
    {E : Set Ω} (input : bandInput (actualBand a s hh x hc) P F s E f q m₀ M₀) :
    let Y := sample D s hh x hc f 0
    Integrable Y P ∧ Integrable (fun ω => Y ω^q) P ∧
    ∀ᵐ ω ∂P, ω ∈ E →
      (rate a c*m₀/2)/2 ≤ P[Y | F s] ω ∧ P[fun z => Y z^q | F s] ω ≤ rate a c*M₀/2 := by
  obtain ⟨i1,i2,hb⟩ := input
  have i₁ := clip_int s hh x hc i1
  have i₂ := clip_int s hh x hc i2
  let G := clip (a:=a) s hh x hc f
  have hq' : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have eq : powerField G q = clip (a:=a) s hh x hc (powerField f q) := by
    funext p
    dsimp only [G,clip,powerField]
    split <;> simp [Real.zero_rpow hq']
  apply shot_pair D s hh x hc mf hf hq hR hsmall hp i₁ (eq.symm ▸ i₂)
  let B := actualBand a s hh x hc
  have e₁ : compensator a G =ᵐ[P] (1/2:ℝ) • bandMean B f :=
    i₁.prod_right_ae.mono (fun ω hω => half_comp a s hh x hc he ω hω)
  have he' : ∀ ω p, powerField f q (ω,swapAt a h c p) = powerField f q (ω,p) := by
    intro ω p; simp only [powerField,he]
  have e₂ : compensator a (powerField G q) =ᵐ[P] (1/2:ℝ) • bandMean B (powerField f q) := by
    rw [eq]
    exact i₂.prod_right_ae.mono (fun ω hω => half_comp a s hh x hc he' ω hω)
  have c₁ := (condExp_congr_ae (m:=F s) e₁).trans
    (condExp_smul (μ:=P) (1/2:ℝ) (bandMean B f) (F s))
  have c₂ := (condExp_congr_ae (m:=F s) e₂).trans
    (condExp_smul (μ:=P) (1/2:ℝ) (bandMean B (powerField f q)) (F s))
  filter_upwards [hb,c₁,c₂] with ω hω h₁ h₂ he₀
  obtain ⟨l,r⟩ := hω he₀
  rw [physical_rate a s hh x hc] at l r
  dsimp only [Pi.smul_apply,smul_eq_mul,B,G] at h₁ h₂
  rw [h₁,h₂]
  unfold rate
  constructor <;> linarith only [l,r]

end DotCM.Gate
#check @DotCM.Gate.clip_int
#print axioms DotCM.Gate.clip_int
#check @DotCM.Gate.band_pair
#print axioms DotCM.Gate.band_pair
