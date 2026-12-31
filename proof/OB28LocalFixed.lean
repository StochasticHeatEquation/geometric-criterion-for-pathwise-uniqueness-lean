import OB28LocalReadIntegral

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

def initSquare (μ ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  let ρ := μ.toMeasure - ν.toMeasure
  (ρ Set.univ)⁻¹ * ∫⁻ y, squareCost y ∂ρ

/-- Ordinary probability, deterministic starts. There is no random starting
state, past sigma field, conditional expectation, or tilted law in this input. -/
def FixedGain (α γ k : ℝ) : Prop :=
  ∀ Cstar G : ℝ, 0 < Cstar → 0 < G →
    ∃ K z : ℝ, 2 < K ∧ 0 < z ∧ z < 1 ∧
    ∀ m0 : ℝ, 0 < m0 → m0 ≤ z → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α) (μ ν : FiniteMeasure ℝ)
        (U V : Paths.Process Ω) (p q : Paths.Field Ω) (i : ℕ), 1 ≤ i →
        SchemePath D b.scheme γ μ U p → SchemePath D b.scheme γ ν V q →
        ν.toMeasure ≤ μ.toMeasure → 0 < pairGap μ ν →
        b.ξ / (zoomSpan i)^k ≤ η → Set.Icc (-R) R ⊆ zoomSet b.A i →
        initSquare μ ν ≠ ∞ → (initSquare μ ν).toReal / zoomSpan i ≤ Cstar →
        zoomSpan i ^ (-k) * (baseHeat ν (64*zoomSpan i)).toReal ≤ Cstar →
        m0 ≤ pairGap μ ν / (zoomSpan i)^(k+1/2) →
        pairGap μ ν / (zoomSpan i)^(k+1/2) ≤ z →
        G ≤ ∫ w, gainPay K (pairGap μ ν) (massDifference U V w (meshScale i)) ∂P

theorem step_span {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ J) :
    meshTime J (i-1) - meshTime J i = meshScale i := by
  have he := mesh_duration hi hj
  unfold zoomSpan at he
  have ha : meshTime J (i-1) = meshTime J i + meshScale i := by
    apply NNReal.eq
    rw [NNReal.coe_add]
    linarith
  rw [ha,add_tsub_cancel_left]

theorem fixed_to_conditional (ha : RootAux.Admissible α γ)
    (h : FixedGain.{v} α γ k) : ScaledGain.{v} α γ k c C := by
  intro Cstar G hc hg
  obtain ⟨K,z,hk,hz,hu,g⟩ := h Cstar G hc hg
  refine ⟨K,z,hk,hz,hu,?_⟩
  intro m0 hm hl
  obtain ⟨η,R,hη,hR,a⟩ := g m0 hm hl
  refine ⟨η,R,hη,hR,?_⟩
  intro Ω m P prob F fc fr J x i hi hj hξ hA Q
  obtain ⟨D,hB,hf,hx,hy⟩ := x.same_driver ha.3 ha.4
  let b : Strong.Fixed α := ⟨x.ξ,x.hξ,x.A,x.interval,hB,hf⟩
  let s := meshTime J i
  let t := meshTime J (i-1)
  have hs : s ≤ t := by
    rw [show s = node J i from mesh_time_node _ _,show t = node J (i-1) from mesh_time_node _ _]
    exact node_anti J (Nat.sub_le i 1)
  have ht : t ≤ 2 := by unfold t; rw [mesh_time_node]; exact node_le _ _
  have l := x.likelihood ha.3 ha.4
  obtain ⟨E,me,ρ,pr,f,R₀,N,r⟩ := readers D b ha s
  have hread := deterministic_read r hx hy l x.pos (show 1 ≤ K by linarith) hs ht
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hh := l.expected_actual J K
  filter_upwards [hread,ac.ae_le x.ordered,hh] with w hw ho e hpos fin profile height lo up
  have hp := hpos s (hs.trans ht)
  obtain ⟨U,V,p,q,hp',hq',eq⟩ := hw hp
  have e' := e i
  change G ≤ (Bias.law P (ratio x.X x.Y x.d) 2)[actualGain x.X x.Y J K i | F (meshTime J i)] w
  rw [← e']
  change G ≤ (massLaw P x.X x.Y x.d)[inc K x.X x.Y x.d (node J i) (node J (i-1)) | F (node J i)] w
  rw [← mesh_time_node J i, ← mesh_time_node J (i-1),eq,
    show t - s = meshScale i from step_span hi hj]
  exact a D b _ _ U V p q i hi hp' hq' (ho s (hs.trans ht)) hp hξ hA fin profile height lo up

end SHEUnified.DC30
end
#check SHEUnified.DC30.step_span
#print axioms SHEUnified.DC30.step_span
#check SHEUnified.DC30.fixed_to_conditional
#print axioms SHEUnified.DC30.fixed_to_conditional
