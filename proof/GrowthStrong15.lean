import GrowthEvent15

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open Unified.Local17.Physical (powerIndex)
open Unified.ManyLog (LogGain)
open scoped NNReal ENNReal
namespace SHEUnified.DC30.Growth15
universe v
variable {α γ ρ c C H ε : ℝ}

def OriginalWithEvent (α γ c C H ε : ℝ) : Prop :=
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U : ℝ, 1 ≤ U ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (ξ : ℝ) (A : Set ℝ) (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        0 < ξ → ξ ≤ η → A.OrdConnected → Set.Icc (-R) R ⊆ A →
        c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        ((α = 2 ∧ A = Set.univ ∧ ∃ W : WhiteNoise P F,
          WhiteEquation W (shifted Set.univ ξ γ) μ X u ∧
          WhiteEquation W (shifted Set.univ ξ γ) ν Y v) ∨
        (Bornology.IsBounded A ∧ ∃ (δ : Stable.Index) (N : Stable.MarkedPRM δ P F),
          α = δ.val ∧ JumpEquation N (shifted A ξ γ) μ X u ∧
          JumpEquation N (shifted A ξ γ) ν Y v)) →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w |
          ∀ t ∈ Set.Icc 0 (1-h),
            U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E

theorem event_of_cases (ok : RootAux.Admissible α γ) (hc : 0 < c) (g : CaseGrowth.{v} α γ c C H ε) :
    OriginalWithEvent.{v} α γ c C H ε := by
  obtain ⟨U,hU,h⟩ := g
  obtain ⟨J₀,hJ⟩ := eventually_atTop.1 h
  refine ⟨U,hU,J₀,?_⟩
  intro J hJ₀ h
  have e : h = (meshScale J : ℝ) := by simp [h,meshScale]
  obtain ⟨η,R,hη,hR,go⟩ := hJ J hJ₀
  refine ⟨η,R,hη,hR,?_⟩
  intro Ω m P p F fc fr ξ A d π hp μ ν X Y u v hξ hs hI hA lo up starts fourth heat driven ordered
  have hd := (mul_pos hc (Real.rpow_pos_of_pos
    (by unfold h; positivity : 0 < h) _)).trans_le lo
  rw [e] at lo up fourth heat ⊢
  let z : OrderedCase P F α γ (growthHeightExponent α γ) c C J :=
    ⟨ξ,A,d,π,hp,μ,ν,X,Y,u,v,hξ,hI,hd,⟨lo,up⟩,starts,fourth,heat,driven,ordered⟩
  obtain ⟨prob,bound⟩ := go z hs hA
  have hpos : 0 < (meshScale J : ℝ) := by unfold meshScale; positivity
  exact ⟨prob,event_at_two (z.likelihood ok.power ok.sub) hpos U H,bound⟩

theorem exact_event_of_unit (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (hk : powerIndex α γ + ρ < 1) (hc : 0 < c) (hlt : c < C)
    (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) (h : UnitGain.{v} α γ) :
    OriginalWithEvent.{v} α γ c C H ε :=
  event_of_cases ⟨ha,ha',hg,hg'⟩ hc (cases_of_unit ⟨ha,ha',hg,hg'⟩ hk hc hlt hH he h)

theorem exact_event_of_log (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (hk : powerIndex α γ + ρ < 1) (hc : 0 < c) (hlt : c < C)
    (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε)
    (h : ∀ Cstar G : ℝ, 0 < Cstar → 0 < G → LogGain.{v} α γ Cstar G) :
    OriginalWithEvent.{v} α γ c C H ε :=
  event_of_cases ⟨ha,ha',hg,hg'⟩ hc (cases_of_log ⟨ha,ha',hg,hg'⟩ hk hc hlt hH he h)

end SHEUnified.DC30.Growth15
end
