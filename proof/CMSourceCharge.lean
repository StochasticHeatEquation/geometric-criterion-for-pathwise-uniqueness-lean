import CMSourcePlace

/-! A single atom, zero when the low edit is unavailable. The
coefficient sample is evaluated before the mark is changed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

open Unified.Local17.Zoom.Jump (markUnit)
variable {h : ℝ≥0}

open SHEUnified.Group11.Source (Z)

variable {ξ γ : ℝ} {f : Ω × Point → ℝ}

def charge (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (ξ γ : ℝ) (mf : Measurable f) : Kernel Ω Z where
  toFun ω := ENNReal.ofReal (changedMass a c ξ γ (sample D s hh x hc f 0)
    (markAt D s hh x hc) ω) • Measure.dirac (sourcePlace D s hh x hc ω)
  measurable' := by
    have m₁ := changed_meas a c ξ γ (sample_meas D s hh x hc mf 0) (markAt_meas D s hh x hc)
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [smul_apply,smul_eq_mul,Measure.dirac_apply' _ hE]
    exact m₁.ennreal_ofReal.mul
      ((measurable_const.indicator hE).comp (place_meas D s hh x hc))

theorem charge_spec (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (ξ γ : ℝ) (mf : Measurable f) (ω : Ω) :
    let S := charge D s hh x hc ξ γ mf ω
    (D.N ω ∉ beforeLow a s hh x hc → S = 0) ∧
    ∀ p, first (actualBand a s hh x hc) p (D.N ω) →
      rank a c (p.2.2/markUnit a h) < 1/2 →
      let z := p.2.2/markUnit a h
      S = ENNReal.ofReal (active ξ γ (f (ω,p)) * (unrank a c (rank a c z + 1/2) - z)) •
        Measure.dirac ((cellTime s h p).toNNReal,cellPosition h x p) := by
  have he := source_formula D s hh x hc f ξ γ ω
  dsimp only [charge,Kernel.coe_mk]
  constructor
  · intro h0
    simp [he.1 h0]
  · intro p hp hl
    rw [he.2 p hp hl,place_at D s hh x hc ω hp hl]

theorem charge_central (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (ξ γ : ℝ) (mf : Measurable f) (ω : Ω) :
    ∀ᵐ z ∂charge D s hh x hc ξ γ mf ω, central z := by
  dsimp only [charge,Kernel.coe_mk]
  have hh' : ∀ᵐ z ∂Measure.dirac (sourcePlace D s hh x hc ω), central z :=
    by simpa only [ae_dirac_eq, Filter.eventually_pure] using place_in D s hh x hc ω
  rw [ae_iff,smul_apply,smul_eq_mul,ae_iff.mp hh',mul_zero]

theorem charge_support (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (ξ γ : ℝ) (mf : Measurable f) :
    DotCM.Mix.supportedBox P (charge D s hh x hc ξ γ mf) :=
  ae_of_all _ fun ω => (charge_central D s hh x hc ξ γ mf ω).mono fun _ hz => central_box hz

theorem charge_mass (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1)
    (mf : Measurable f) (hp : ∀ p, 0 ≤ f p) (ω : Ω) :
    (charge D s hh x hc ξ γ mf ω univ).toReal =
      changedMass a c ξ γ (sample D s hh x hc f 0) (markAt D s hh x hc) ω := by
  obtain ⟨hv,hz,hl⟩ := sample_valid D s hh x hc hp ω
  have h0 := (cost_pair a hc hz hl hξ hg hg' (by norm_num : (1:ℝ)<2) zero_lt_one hv).1
  dsimp only [charge,Kernel.coe_mk]
  rw [smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.toReal_ofReal h0

end DotCM.Gate
#check @DotCM.Gate.charge_spec
#print axioms DotCM.Gate.charge_spec
#check @DotCM.Gate.charge_central
#print axioms DotCM.Gate.charge_central
#check @DotCM.Gate.charge_support
#print axioms DotCM.Gate.charge_support
#check @DotCM.Gate.charge_mass
#print axioms DotCM.Gate.charge_mass
