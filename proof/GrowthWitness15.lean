import Unified.VisitMicro.Unit
import OB28LocalUnitPass

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30.Growth15
universe v

open Unified.TerminalInterval
open Unified.Local17.Physical (focus powerIndex)
open Unified.Local17.Zoom (process changed field noise)
open Unified.Local17.Zoom.Jump (scaledPRM)
open Dot03Bridge.ScaleScheme (pre pre_bounded pre_interval zoom)
open Unified.ManyLog (LogGain)
open Unified.VisitMicro (prob_mass scale_measure)

variable {α γ k c C Cstar G K z m0 η R : ℝ}

/-- An actual lower bound for the L37 length-two log integrand at fixed witnesses. -/
def LogAt (α γ Cstar G K z m0 η R : ℝ) : Prop :=
  ∀ p : Unified.ManyLog.Pair.{v} α γ, G23.Sampling.Within η R p.coef.ξ p.coef.A →
    p.Box Cstar → m0 ≤ p.m → p.m ≤ z → G ≤ p.gain K

def UnitAt (α γ Cstar G K z m0 η R : ℝ) : Prop :=
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α) (μ ν : FiniteMeasure ℝ)
        (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (d : ℝ)
        (π : Measure ℝ) [IsProbabilityMeasure π],
        SchemePath D b.scheme γ μ X u → SchemePath D b.scheme γ ν Y v →
        (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w).toMeasure ≤ (X t w).toMeasure) →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        b.ξ ≤ η → Set.Icc (-R) R ⊆ b.A →
        (∫⁻ y, squareCost y ∂π) ≤ ENNReal.ofReal Cstar →
        HeatStart.evolve ν 64 0 ≤ Cstar → m0 ≤ d → d ≤ z →
        let Q := Bias.law P (ratio X Y d) 2
        G ≤ ∫ w, min K (Real.log (ratio X Y d 2 w)) ∂Q

def FixedAt (α γ k Cstar G K z m0 η R : ℝ) : Prop :=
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

def ScaledAt (α γ k c C Cstar G K z m0 η R : ℝ) : Prop :=
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {J : ℕ}
        (x : OrderedCase P F α γ k c C J) (i : ℕ), 1 ≤ i → i ≤ J →
        x.ξ / (zoomSpan i)^k ≤ η → Set.Icc (-R) R ⊆ zoomSet x.A i →
        let Q := tilted x
        ∀ᵐ w ∂Q, (∀ t ≤ 2, 0 < massDifference x.X x.Y w t) →
          normalized x.X x.Y (meshTime J i) squareCost w ≠ ∞ →
          zoomProfile x.X x.Y J i w ≤ Cstar → zoomHeight x.Y J i k w ≤ Cstar →
          m0 ≤ massDifference x.X x.Y w (meshTime J i) / (zoomSpan i)^(k+1/2) →
          massDifference x.X x.Y w (meshTime J i) / (zoomSpan i)^(k+1/2) ≤ z →
          G ≤ Q[actualGain x.X x.Y J K i | F (meshTime J i)] w


theorem log_at_unit (hm0 : 0 < m0) (g : LogAt.{v} α γ Cstar G K z m0 η R) :
    UnitAt.{v} α γ Cstar G K z m0 η R := by
  intro Ω m P inst F fc fr D b μ ν X Y x y d π hπ hx hy ho hi hξ hA hs hb hlo hhi
  let p₀ : FiniteMeasure ℝ := ⟨π,inferInstance⟩
  have eq : μ = ν + d.toNNReal • p₀ := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add,scale_measure]
    exact hi
  rw [eq] at hx
  let p : Unified.ManyLog.Pair.{v} α γ :=
    { Ω := Ω, P := P, F := F, input := D, coef := b
      base := ν, inc := d.toNNReal • p₀
      X := X, Y := Y, x := x, y := y, upper := hx, lower := hy, order := ho
      m := d, m_pos := hm0.trans_le hlo, π₀ := p₀
      π_prob := @prob_mass p₀ hπ, inc_eq := rfl }
  exact g p ⟨b.pos,hξ,hA⟩ ⟨hb,hs⟩ hlo hhi


theorem unit_at_fixed (hm : 0 < m0)
    (a : UnitAt.{v} α γ Cstar G K z m0 η R) :
    FixedAt.{v} α γ (powerIndex α γ) Cstar G K z m0 η R := by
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


theorem fixed_at_scaled (ha : RootAux.Admissible α γ) (hk : 2 < K)
    (a : FixedAt.{v} α γ k Cstar G K z m0 η R) :
    ScaledAt.{v} α γ k c C Cstar G K z m0 η R := by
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


/-- No re-selection of the radius, cutoff or thresholds, even across all c,C. -/
theorem log_same_witnesses (ok : RootAux.Admissible α γ)
    (h : LogGain.{v} α γ Cstar G) :
    ∃ K z : ℝ, 2 < K ∧ 0 < z ∧ z < 1 ∧
      ∀ m0 : ℝ, 0 < m0 → m0 ≤ z → ∃ η R : ℝ, 0 < η ∧ 0 < R ∧
        LogAt.{v} α γ Cstar G K z m0 η R ∧
        UnitAt.{v} α γ Cstar G K z m0 η R ∧
        FixedAt.{v} α γ (powerIndex α γ) Cstar G K z m0 η R ∧
        ∀ c C : ℝ, ScaledAt.{v} α γ (powerIndex α γ) c C Cstar G K z m0 η R := by
  obtain ⟨K,z,hK,hz,hz',go⟩ := h
  refine ⟨K,z,hK,hz,hz',?_⟩
  intro m0 hm hz0
  obtain ⟨η,R,hη,hR,hg⟩ := go m0 hm hz0
  have hu : UnitAt.{v} α γ Cstar G K z m0 η R := log_at_unit hm hg
  have hf : FixedAt.{v} α γ (powerIndex α γ) Cstar G K z m0 η R := unit_at_fixed hm hu
  exact ⟨η,R,hη,hR,hg,hu,hf,fun _ _ => fixed_at_scaled ok hK hf⟩

theorem scaled_of_unit (ok : RootAux.Admissible α γ) (h : UnitGain.{v} α γ) :
    ScaledGain.{v} α γ (growthHeightExponent α γ) c C := by
  intro Cstar G hCstar hG
  obtain ⟨K,z,hK,hz,hz',go⟩ := h Cstar G hCstar hG
  refine ⟨K,z,hK,hz,hz',?_⟩
  intro m0 hm hz0
  obtain ⟨η,R,hη,hR,hg⟩ := go m0 hm hz0
  have hu : UnitAt.{v} α γ Cstar G K z m0 η R := hg
  exact ⟨η,R,hη,hR,fixed_at_scaled (c:=c) (C:=C) ok hK (unit_at_fixed hm hu)⟩

theorem scaled_of_log (ok : RootAux.Admissible α γ)
    (h : ∀ Cstar G : ℝ, 0 < Cstar → 0 < G → LogGain.{v} α γ Cstar G) :
    ScaledGain.{v} α γ (growthHeightExponent α γ) c C := by
  intro Cstar G hCstar hG
  obtain ⟨K,z,hK,hz,hz',go⟩ := log_same_witnesses ok (h Cstar G hCstar hG)
  refine ⟨K,z,hK,hz,hz',?_⟩
  intro m0 hm hz0
  obtain ⟨η,R,hη,hR,_,_,_,hs⟩ := go m0 hm hz0
  exact ⟨η,R,hη,hR.le,hs c C⟩

end SHEUnified.DC30.Growth15
end
