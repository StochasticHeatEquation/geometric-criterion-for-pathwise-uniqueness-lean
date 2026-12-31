import Unified.ManyLog.Physical

/-! L22 GrowthV12. This file only changes the packaging of the start.
No restart, spatial dilation, change of law, or uniformisation occurs here. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
namespace Unified.VisitMicro
open ManyLog Local16
universe u
variable {α γ : ℝ}

/-- GrowthV12 OB28LocalUnit, with the original squareCost definition unfolded.
The consumer proves equality to the imported proposition by reflexivity. -/
def Endpoint (α γ : ℝ) : Prop :=
  ∀ Cstar G : ℝ, 0 < Cstar → 0 < G →
    ∃ K z : ℝ, 2 < K ∧ 0 < z ∧ z < 1 ∧
    ∀ m0 : ℝ, 0 < m0 → m0 ≤ z → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α) (μ ν : FiniteMeasure ℝ)
        (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (d : ℝ)
        (π : Measure ℝ) [IsProbabilityMeasure π],
        SchemePath D b.scheme γ μ X u → SchemePath D b.scheme γ ν Y v →
        (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w).toMeasure ≤ (X t w).toMeasure) →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        b.ξ ≤ η → Set.Icc (-R) R ⊆ b.A →
        (∫⁻ y, ENNReal.ofReal (y^2) ∂π) ≤ ENNReal.ofReal Cstar →
        HeatStart.evolve ν 64 0 ≤ Cstar → m0 ≤ d → d ≤ z →
        let Q := Bias.law P (ratio X Y d) 2
        G ≤ ∫ w, min K (Real.log (ratio X Y d 2 w)) ∂Q

theorem scale_measure (π : FiniteMeasure ℝ) (d : ℝ) :
    (d.toNNReal • π).toMeasure = ENNReal.ofReal d • π.toMeasure := by
  rw [FiniteMeasure.toMeasure_smul]
  ext s hs
  rw [smul_apply,smul_apply]
  rfl

theorem prob_mass (π : FiniteMeasure ℝ) [IsProbabilityMeasure π.toMeasure] :
    π.mass = 1 := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,ENNReal.coe_one]
  exact measure_univ

theorem endpoint_of_log (h : ∀ C G : ℝ, 0 < C → 0 < G → LogGain.{u} α γ C G) :
    Endpoint.{u} α γ := by
  intro C G hC hG
  obtain ⟨K,z,hK,hz,hz',run⟩ := h C G hC hG
  refine ⟨K,z,hK,hz,hz',?_⟩
  intro m0 hm0 hz0
  obtain ⟨η,R,hη,hR,g⟩ := run m0 hm0 hz0
  refine ⟨η,R,hη,hR.le,?_⟩
  intro Ω m P inst F fc fr D b μ ν X Y x y d π hπ hx hy ho hi hξ hA hs hb hlo hhi
  let p₀ : FiniteMeasure ℝ := ⟨π,inferInstance⟩
  have eq : μ = ν + d.toNNReal • p₀ := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add,scale_measure]
    exact hi
  rw [eq] at hx
  let p : Pair.{u} α γ :=
    { Ω := Ω, P := P, F := F, input := D, coef := b
      base := ν, inc := d.toNNReal • p₀
      X := X, Y := Y, x := x, y := y, upper := hx, lower := hy, order := ho
      m := d, m_pos := hm0.trans_le hlo, π₀ := p₀
      π_prob := @prob_mass p₀ hπ, inc_eq := rfl }
  exact g p ⟨b.pos,hξ,hA⟩ ⟨hb,hs⟩ hlo hhi

end Unified.VisitMicro
