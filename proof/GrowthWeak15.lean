import GrowthEndpoint15
import DS5V10Growth

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open Unified.Local17.Physical (powerIndex)
open Unified.ManyLog (LogGain)
open scoped NNReal ENNReal
namespace SHEUnified.DC30.Growth15
universe v
variable {α γ ρ c C H ε : ℝ}

/-- The dyadic smallness convention for a real threshold. -/
theorem mesh_order_iff (n J : ℕ) :
    ((2:ℝ)^J)⁻¹ ≤ ((2:ℝ)^n)⁻¹ ↔ n ≤ J := by
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)

/-- Same-driver, weak SchemePath input. All thresholds are fixed before
    selecting the probability space, coefficient, noise, starts or paths. -/
def WeakGrowth (α γ c C H ε : ℝ) : Prop :=
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U δ : ℝ, 1 ≤ U ∧ 0 < δ ∧ ∀ J : ℕ,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    h ≤ δ → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α)
        (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        b.ξ ≤ η → Set.Icc (-R) R ⊆ b.A → c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        SchemePath D b.scheme γ μ X u → SchemePath D b.scheme γ ν Y v →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w | ∀ t ∈ Set.Icc 0 (1-h),
          U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E

theorem weak_of_unit (ok : RootAux.Admissible α γ)
    (hk : powerIndex α γ + ρ < 1) (hc : 0 < c) (hlt : c < C)
    (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) (unit : UnitGain.{v} α γ) :
    WeakGrowth.{v} α γ c C H ε := by
  obtain ⟨U,hU,hg⟩ := DS5.V10.windowOfLogGain.{v}
    ok.lower ok.upper ok.power ok.sub hk hc hlt hH he (fun _ => unit)
  obtain ⟨J₀,hJ⟩ := eventually_atTop.1 hg
  refine ⟨U,((2:ℝ)^J₀)⁻¹,hU,by positivity,?_⟩
  intro J h hh
  have e : h = (meshScale J : ℝ) := by simp [h,meshScale]
  obtain ⟨η,R,hη,hR,go⟩ := hJ J ((mesh_order_iff J₀ J).mp hh)
  refine ⟨η,R,hη,hR,?_⟩
  intro Ω m P p F fc fr D b d π hp μ ν X Y u v hs hA lo up starts fourth heat hx hy ordered
  have hd := (mul_pos hc (Real.rpow_pos_of_pos
    (by unfold h; positivity : 0 < h) _)).trans_le lo
  rw [e] at lo up fourth heat ⊢
  let z : DS5.V10.SchemeCase P F α γ (growthHeightExponent α γ) c C J :=
    ⟨b.ξ,b.A,d,π,hp,μ,ν,X,Y,u,v,b.pos,b.interval,hd,⟨lo,up⟩,starts,fourth,heat,
      ⟨D,b.bounded,b.full,hx,hy⟩,ordered⟩
  obtain ⟨prob,bound⟩ := go z hs hA
  have hpos : 0 < (meshScale J : ℝ) := by unfold meshScale; positivity
  exact ⟨prob,event_at_two (z.likelihood ok.power ok.sub) hpos U H,bound⟩

theorem weak_of_log (ok : RootAux.Admissible α γ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hlt : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε)
    (gain : ∀ Cstar G : ℝ, 0 < Cstar → 0 < G → LogGain.{v} α γ Cstar G) :
    WeakGrowth.{v} α γ c C H ε :=
  weak_of_unit ok hk hc hlt hH he (Unified.VisitMicro.unit_of_log gain)

/-- One deterministic gain theorem supplies both original solution formulations. -/
theorem ordered_growth_both (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (hk : powerIndex α γ + ρ < 1)
    (gain : ∀ Cstar G : ℝ, 0 < Cstar → 0 < G → LogGain.{v} α γ Cstar G) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, powerIndex α γ + 1/2 < H → 0 < ε →
      OriginalWithEvent.{v} α γ c C H ε ∧ WeakGrowth.{v} α γ c C H ε := by
  intro c C hc hlt H ε hH he
  exact ⟨exact_event_of_log ha ha' hg hg' hk hc hlt hH he gain,
    weak_of_log ⟨ha,ha',hg,hg'⟩ hk hc hlt hH he gain⟩

end SHEUnified.DC30.Growth15
end
