import DS5GateS25Marked09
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


theorem true_selected {i : Stable.Index} {d B : ℝ}
    {p r : Trial (probLaw i) (Config.F i) Q H a K A h}
    {X : Paths.Process (Sample i)} {θ : Sample i → Sample i} {Δ : Sample i → State}
    {S : Set (Sample i)}
    (sel : ∀ᵐ z ∂probLaw i, z ∈ S → z ∈ selected p X θ Δ (.marked (driver i)) k d B ∧ θ z ≠ z)
    (time : r.t = p.t) (space : r.x = p.x) (pay : r.w =ᵐ[probLaw i] p.w) (cut : r.cut = S) :
    ∀ᵐ z ∂(probLaw i).restrict r.cut, z ∈ selected r X θ Δ (.marked (driver i)) k d 0 := by
  filter_upwards [ae_restrict_mem ((Config.F i).le _ _ r.mc),
    ae_restrict_of_ae sel,ae_restrict_of_ae pay] with z hz h he
  obtain ⟨w,e,l,u,prof,_⟩ := (h (cut ▸ hz)).1
  change 0 < r.w z ∧ X r.t (θ z) = X r.t z + Δ z ∧ _
  rw [he,time]
  refine ⟨w,e,l,u,?_,by simp [coordinate]⟩
  rw [space]
  exact prof

theorem marked_price (i : Stable.Index) (hL : 0 < L)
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
      ∀ {Q H K : ℝ} (_hq : 2 < Q) (_hk : 0 < K) (hh : 0 < h) (j : labels h),
      ∃ hA : 0 ≤ A,
      let p := seed (probLaw i) Q H K hA e hh j
      let edit := Push.upper i p.t p.x ε h he hh
      let θ := edit.transform
      ∃ (Δ : Sample i → State) (S : Set (Sample i)),
        Measurable[Config.F i p.t] Δ ∧ MeasurableSet[Config.F i p.t] S ∧ S ⊆ edit.active ∧
        Ticket p X θ Δ (.marked (driver i)) (powerIndex i.val γ) d K₀ p₀ ∧
        (∀ᵐ z ∂(probLaw i).restrict S,
          0 < p.w z ∧ X p.t (θ z) = X p.t z + Δ z ∧
          d*h^(powerIndex i.val γ+1/2) ≤ total (Δ z) ∧
          total (Δ z) ≤ A*h^(powerIndex i.val γ+1/2) ∧
          Profile p.x (powerIndex i.val γ) A h (Δ z) (X p.t z)) ∧
        (∀ᵐ z ∂probLaw i, 0 < p.w z → p₀ ≤
          (condExp (Config.F i (p.t-h.toNNReal)) (probLaw i) (flag S)) z) ∧
        ∀ r : Trial (probLaw i) (Config.F i) Q H (powerIndex i.val γ+1/2) K A h,
          r.t = p.t → r.x = p.x → r.w =ᵐ[probLaw i] p.w → r.cut = S →
          (∀ᵐ z ∂(probLaw i).restrict r.cut,
            z ∈ selected r X θ Δ (.marked (driver i)) (powerIndex i.val γ) d 0) ∧
          (∀ᵐ z ∂probLaw i, 0 < r.w z → p₀ ≤
            condExp (Config.F i (r.t-h.toNNReal)) (probLaw i) r.gate z) ∧
          (h ≤ 1/8 →
            let low := Push.lower i p.t p.x ε h he hh
            let D := Push.image low S
            Swap (probLaw i) (Config.F i) p.t (futureArray (driver i) p.t) S D θ low.transform ∧
            MapsTo θ S D ∧ DS5.Grid.TestDensity (probLaw i) S θ 1 ∧
            (∀ᵐ z ∂(probLaw i).restrict S, r.w (θ z) = r.w z) ∧
            (∀ᵐ z ∂(probLaw i).restrict S, ∃ y y' : Stable.Point,
              y.2.2 ≤ (1+ε) * h ^ (3/(2*i.val)) ∧ y'.2.2 ≤ (1+ε) * h ^ (3/(2*i.val)) ∧
              (driver i).N (θ z) + Measure.dirac y = (driver i).N z + Measure.dirac y')) := by
  obtain ⟨ξ₀,hξ,small⟩ := marked_tickets.{0} i hL hγ hγ' hj hq hb hb' hc
  refine ⟨ξ₀,hξ,?_⟩
  filter_upwards [small] with ε hε
  obtain ⟨he,d,A₀,K₀,p₀,hd,hA,hK,hp,proof⟩ := hε
  refine ⟨he,d,A₀,K₀,p₀,hd,hA,hK,hp,?_⟩
  intro N hN h hpow μ X u reg β A cap sol room w e Q H K hQ hk hh j
  obtain ⟨ha,_,Δ,md,_,tick,S,ms,inside,sel,gate,_⟩ :=
    proof N hN hpow reg cap sol room e (H:=H) 1 1 hQ hk hh j
  refine ⟨ha,?_⟩
  intro p edit θ
  refine ⟨Δ,S,md,ms,inside,tick,?_,gate,?_⟩
  · filter_upwards [ae_restrict_mem ((Config.F i).le _ _ ms),ae_restrict_of_ae sel] with z hz h
    obtain ⟨w,e,l,u,prof,_⟩ := (h hz).1
    exact ⟨w,e,l,u,prof⟩
  intro r t x pay cut
  refine ⟨true_selected sel t x pay cut,gate_trim (p:=p) ms gate r t
    (pay.mono fun _ h hp => h ▸ hp) (ae_of_all _ fun _ hz => cut.symm ▸ hz),?_⟩
  intro hs
  have a : r.cut ⊆ (Push.upper i r.t r.x ε h he hh).active := by
    rw [cut,t,x]
    exact inside
  have b := Push.physical_pair (p:=r) he hh hs a
  rw [cut,t,x] at b
  exact b

#print axioms true_selected
#print axioms marked_price
end DS5.Gate09
