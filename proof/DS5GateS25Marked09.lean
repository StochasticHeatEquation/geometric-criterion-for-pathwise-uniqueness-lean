import DS5GateS25Active09
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.RealRows
open RectangleScreen (Label t x)
open Unified.DotTakeover.Zoom (flag)
open scoped NNReal ENNReal ProbabilityTheory Classical
namespace DS5.Gate09
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q Q H a β K A D L B k b c C h R p₀ B₀ γ : ℝ}
    {U : Paths.Process Ω} {N : ℕ} {μ : State} {v₀ : Label h → Ω → ℝ}
open DS5.Config (Sample probLaw driver)
open Group17.StableArray (futureArray)
open DS5.Cut (StartReading)
open Unified.Theory07.Killing (s)

theorem marked_tickets (i : Stable.Index) (hL : 0 < L)
    (hγ : 1/(i.val:ℝ) ≤ γ) (hγ' : γ < 1) (hj : i.val*γ < q) (hq : q < i.val)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∃ he : 0 < ε,
    ∃ d A₀ K₀ p₀ : ℝ, 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
      ∀ {μ : State} {X : Paths.Process (Sample i)} {u : Paths.Field (Sample i)} (reg : Fixed i.val)
      {β A : ℝ}, A₀ ≤ A → MarkedPath (driver i) reg.scheme γ μ X u →
      Room reg (ξ₀ * h^(powerIndex i.val γ)) 1 →
      ∀ {w : Label h → Sample i → ℝ},
      ∀ e : Eligible (Config.F i) X w (powerIndex i.val γ) β L b C N,
      ∀ {Q H K : ℝ} (D R : ℝ) (hq : 2 < Q) (hk : 0 < K) (hh : 0 < h) (j : labels h),
      ∃ hA : 0 ≤ A,
      let p := seed (probLaw i) Q H K hA e hh j
      let edit := Push.upper i p.t p.x ε h he hh
      let θ := edit.transform
      (∀ᵐ z ∂probLaw i, ∀ t ≤ (1:ℝ≥0),
        (X (p.t-h.toNNReal+h.toNNReal*t) z).toMeasure ≤
        (X (p.t-h.toNNReal+h.toNNReal*t) (θ z)).toMeasure) ∧
      ∃ Δ : Sample i → State, Measurable[Config.F i p.t] Δ ∧
        (∀ᵐ z ∂probLaw i, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) ∧
        Ticket p X θ Δ (.marked (driver i)) (powerIndex i.val γ) d K₀ p₀ ∧
        ∃ S : Set (Sample i), MeasurableSet[Config.F i p.t] S ∧ S ⊆ edit.active ∧
          (∀ᵐ z ∂probLaw i, z ∈ S → z ∈ selected p X θ Δ (.marked (driver i))
            (powerIndex i.val γ) d K₀ ∧ θ z ≠ z) ∧
          (∀ᵐ z ∂probLaw i, 0 < p.w z → p₀ ≤
            (condExp (Config.F i (p.t-h.toNNReal)) (probLaw i) (flag S)) z) ∧
          ∀ (p₁ n : Trial (probLaw i) (Config.F i) Q H (powerIndex i.val γ+1/2) K A h)
            (η : Sample i → Sample i) (J : ℕ) (hj : h = s J),
            p₁.t = p.t → p₁.x = p.x → p₁.w =ᵐ[probLaw i] p.w → (∀ᵐ z ∂probLaw i, z ∈ p₁.cut ↔ z ∈ S) →
            EditsAt p₁ n X (futureArray (driver i)) θ η Δ d →
            (∀ me : MeasurableSet (p₁.success (R⁻¹/2) R),
              FarPair.OnStable (p₁.label D hq hk (hj.symm ▸ Unified.Theory07.Killing.s_pos J) me) (driver i)) →
            (∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q' : Measure Ξ) (_ : IsProbabilityMeasure Q')
              (B : ℝ≥0 → Ξ → ℝ), IsBrownianReal B Q' ∧ StartReading p₁ Δ B Q' J) →
            Before.{0,w} p₁ n X θ (futureArray (driver i)) (powerIndex i.val γ) d p₀ J := by
  obtain ⟨ξ₀,hξ,small⟩ := marked_trials.{0} i hL hγ hγ' hj hq hb hb' hc
  refine ⟨ξ₀,hξ,?_⟩
  filter_upwards [small] with ε hε
  obtain ⟨he,d,A₀,K₀,p₀,hd,hA,hK,hp,proof⟩ := hε
  refine ⟨he,d,A₀,K₀,p₀,hd,hA,hK,hp,?_⟩
  intro N hN h hpow μ X u reg β A cap sol room w e Q H K D R hQ hk hh j
  refine ⟨hA.le.trans cap,?_⟩
  intro p edit θ
  have hu : h ≤ 1 := hpow.trans_le (pow_le_one₀ hb.le hb'.le)
  have ht : h.toNNReal ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  have bounds := room_at_scale p hh hu room
  have sh := actual_raise i ht hh p.x he
  have ord := original_marked_order i ht hh p.x he reg sol (bounds.2 i.property.2)
  obtain ⟨Δ,md,eq,tick⟩ := proof N hN hpow p (driver i) reg cap sol
    (seed_screen e hh _ j) room hh θ sh
  have ad : RootAux.Admissible i.val γ := ⟨i.property.1,i.property.2.le,hγ,hγ'⟩
  obtain ⟨S,ms,sel,gate,finishRow⟩ :=
    DS5.RealRows.marked_ticket.{0,w} (reg:=reg) ad sol tick D R hQ hk
  obtain ⟨mh,cut,prob⟩ := stable_active i hh hu he p ms (sel.mono fun _ h hz => (h hz).2)
  refine ⟨ord,Δ,md,eq,tick,S ∩ edit.active,mh,inter_subset_right,?_,?_,?_⟩
  · exact sel.mono fun _ h hz => h hz.1
  · filter_upwards [prob,gate] with z hz hg hw
    exact (hg hw).trans_eq hz.symm
  intro p₁ n η J hj st sx sw sc
  exact finishRow p₁ n η J hj st sx sw (sc.and cut |>.mono fun _ h => h.1.trans h.2)

#print axioms marked_tickets
end DS5.Gate09
