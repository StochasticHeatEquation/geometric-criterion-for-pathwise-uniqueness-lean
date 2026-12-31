import OB28LocalUnit

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.TerminalInterval
variable {X Y : Paths.Process Ω} {d K : ℝ} {s t : ℝ≥0}

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {f : Strong.Reader E} {R N : Ω → E} {D : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}

open Unified.Local17.Physical (focus powerIndex)
open Unified.Local17.Zoom (process changed field noise)
open Unified.Local17.Zoom.Jump (scaledPRM)
open Dot03Bridge.ScaleScheme (pre pre_bounded pre_interval zoom)
variable {T : ℝ≥0}

theorem unit_to_fixed (g : UnitGain.{v} α γ) :
    FixedGain.{v} α γ (powerIndex α γ) := by
  intro Cstar G hc hg
  obtain ⟨K,z,hk,hz,hu,u⟩ := g Cstar G hc hg
  refine ⟨K,z,hk,hz,hu,?_⟩
  intro m0 hm hl
  obtain ⟨η,R,hη,hR,a⟩ := u m0 hm hl
  refine ⟨η,R,hη,hR,?_⟩
  intro Ω m P prob F fc fr D b μ ν U V p q i _ x y ho hd hξ hA hf hs hh lo up
  let k := powerIndex α γ
  let T := (zoomSpan i).toNNReal
  have e : (T:ℝ) = zoomSpan i := Real.coe_toNNReal _ (span_pos i).le
  have hT : 0 < T := NNReal.coe_pos.mp (e.symm ▸ span_pos i)
  have et : T * 2 = meshScale i := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_ofNat,e,zoomSpan]
    ring
  let B := zoomFixed b hT k
  obtain ⟨L,x',y'⟩ := zoom_pair (b:=b) (D:=D) (γ:=γ) hT x y
  have hle := focus_le ho T k
  let d := pairGap (focus T k 0 μ) (focus T k 0 ν)
  have ed : d = pairGap μ ν / (zoomSpan i)^(k+1/2) := by
    unfold d
    rw [focus_gap hT,e]
  have hlo : m0 ≤ d := ed.symm ▸ lo
  have hup : d ≤ z := ed.symm ▸ up
  have hd' := hm.trans_le hlo
  obtain ⟨π,hπ,heq,hpi⟩ := init_law hle hd'
  have hξ' : B.ξ ≤ η := by
    change (T:ℝ)^(-k)*b.ξ ≤ η
    rw [Dot03Bridge.ScaleScheme.shift hT,e]
    exact hξ
  have hA' : Set.Icc (-R) R ⊆ B.A := by
    intro x hx
    change 0 + Real.sqrt (T:ℝ) * x ∈ b.A
    rw [zero_add,e]
    exact hA hx
  have hs' : (∫⁻ y, squareCost y ∂π) ≤ ENNReal.ofReal Cstar := by
    rw [hpi]
    apply focus_square_bound hT k ho hf
    rw [e]
    exact hs
  have hh' : HeatStart.evolve (focus T k 0 ν) 64 0 ≤ Cstar := by
    rw [← base_evolve _ (by norm_num),focus_base hT,e]
    exact hh
  have horder := Strong.pathwise_order (d:=L) (b:=B) y' x' hle
  have hi := a L B _ _ _ _ _ _ d π x' y' (horder.mono fun _ h t _ => h t)
    heq hξ' hA' hs' hh' hlo hup
  dsimp only at hi
  rw [biased_pay (D:=L) (b:=B) x' y' horder hd'] at hi
  refine hi.trans_eq (integral_congr_ae (ae_of_all _ fun w => ?_))
  rw [← et]
  exact focus_pay hT k K μ ν U V w

/-- Only the deterministic length-two log-gain estimate remains.
The restart, the conditional bias, both noise rescalings, the entire mesh
and all-time passage use the original physical probability space. -/
theorem ordered_growth_of_log_gain {ρ H ε : ℝ}
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (hr : growthHeightExponent α γ + ρ < 1)
    (hc : 0 < c) (hlt : c < C) (hH : growthHeightExponent α γ + 1/2 < H)
    (he : 0 < ε) (hlog : growthHeightExponent α γ + ρ < 1 →
      UnitGain.{v} α γ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ᶠ J : ℕ in atTop, ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (z : OrderedCase P F α γ (growthHeightExponent α γ) c C J),
        z.ξ ≤ η → Set.Icc (-R) R ⊆ z.A →
        let Q := Bias.law P (ratio z.X z.Y z.d) 2
        IsProbabilityMeasure Q ∧ 1-ε ≤ Q.real {w |
          ∀ t ∈ Set.Icc 0 (1-(meshScale J : ℝ)),
          U⁻¹ * ((meshScale J : ℝ)+t)^H ≤ massDifference z.X z.Y w t.toNNReal ∧
            massDifference z.X z.Y w t.toNNReal ≤ U} := by
  exact ordered_growth_reduction ha ha' hg hg' hr hc hlt hH he
    (fun r => fixed_to_conditional ⟨ha,ha',hg,hg'⟩ (unit_to_fixed (hlog r)))

end SHEUnified.DC30
end
#check SHEUnified.DC30.unit_to_fixed
#print axioms SHEUnified.DC30.unit_to_fixed
#check SHEUnified.DC30.ordered_growth_of_log_gain
#print axioms SHEUnified.DC30.ordered_growth_of_log_gain
