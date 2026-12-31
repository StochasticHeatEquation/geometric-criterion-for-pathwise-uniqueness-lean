import Unified.Local16.BiasPrefixWeakActual
import DS5GateS25Price09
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
set_option maxHeartbeats 4000000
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


open Unified.Theory07.Killing (s_pos s_anti)

theorem marked_room (i : Stable.Index) {ξ ξ₁ : ℝ} (hξ : 0 < ξ) (h₁ : 0 < ξ₁) (R : ℝ) :
    ∃ reg : Fixed i.val, Room reg ξ R ∧ Room reg ξ₁ 1 := by
  let M := max R 1 + 1
  let a : Fixed i.val :=
    ⟨min ξ ξ₁,lt_min hξ h₁,Icc (-M) M,ordConnected_Icc,fun _ => isCompact_Icc.isBounded,
      fun h => False.elim (i.property.2.ne h)⟩
  have bound (s : ℝ) (e : s+1 ≤ M) : Icc (-(s+1)) (s+1) ⊆ a.A :=
    Icc_subset_Icc (neg_le_neg e) e
  exact ⟨a,⟨min_le_left _ _,fun _ => bound R (add_le_add (le_max_left _ _) le_rfl)⟩,
    min_le_right _ _,fun _ => bound 1 (add_le_add (le_max_right _ _) le_rfl)⟩

theorem physical_marked_tickets (i : Stable.Index) (μ : State) (hL : 0 < L)
    (hγ : 1/(i.val:ℝ) ≤ γ) (hγ' : γ < 1) {I : ℕ} (hi : 3 ≤ I) (hc : 0 < C) :
    let k := growthHeightExponent i.val γ
    ∃ ε d A₀ p₀ : ℝ, ∃ he : 0 < ε, ε < 1 ∧ 0 < d ∧ 0 < A₀ ∧ 0 < p₀ ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ξ R : ℝ, 0 < ξ → 0 < R →
        let h := s (I*N)
        h = (s I)^N ∧ h ≤ 1/8 ∧
        ∃ reg : Fixed i.val, Room reg ξ R ∧
        (∃ X u, MarkedPath (driver i) reg.scheme γ μ X u) ∧
        ∀ {X : Paths.Process (Sample i)} {u : Paths.Field (Sample i)},
          MarkedPath (driver i) reg.scheme γ μ X u →
          ∀ {β : ℝ} {w : Label h → Sample i → ℝ},
          Eligible (Config.F i) X w k β L (s I) C N →
          ∀ {Q K A : ℝ}, 2 < Q → 0 < K → A₀ ≤ A →
          ∃ (δ : labels h → Sample i → State) (cut : labels h → Set (Sample i)),
          ∀ j : labels h,
          let t := j.val.1.toNNReal
          let x := j.val.2
          let v := byLabel (s_pos (I*N)) w j
          let B := Push.upper i t x ε h he (s_pos (I*N))
          (t:ℝ) = j.val.1 ∧ Measurable[Config.F i t] (δ j) ∧
          Measurable[Config.F i (t-h.toNNReal)] v ∧
          (∀ᵐ z ∂probLaw i, 0 ≤ v z ∧ v z ≤ h^(k+1/2)) ∧
          MeasurableSet[Config.F i t] (cut j) ∧ cut j ⊆ B.active ∧
          (∀ᵐ z ∂(probLaw i).restrict (cut j), 0 < v z ∧
            X t (B.transform z) = X t z + δ j z ∧
            d*h^(k+1/2) ≤ total (δ j z) ∧ total (δ j z) ≤ A*h^(k+1/2) ∧
            Profile x k A h (δ j z) (X t z)) ∧
          (∀ᵐ z ∂probLaw i, 0 < v z → p₀ ≤
            condExp (Config.F i (t-h.toNNReal)) (probLaw i) ((cut j).indicator (fun _ => (1:ℝ))) z) := by
  intro k
  obtain ⟨q,hj,hq⟩ := exists_between (show i.val * γ < i.val from
    mul_lt_of_lt_one_right (zero_lt_one.trans i.property.1) hγ')
  have sb : s I ≤ 1/8 := (s_anti hi).trans (by norm_num [s])
  obtain ⟨ξ₀,hξ₀,small⟩ := marked_price i hL hγ hγ' hj hq (s_pos I) (by linarith) hc
  obtain ⟨ε,⟨he,d,A₀,K₀,p₀,hd,hA,hK,hp,price⟩,lt⟩ :=
    (small.and (show ∀ᶠ y : ℝ in 𝓝[>] 0, y < 1 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))).exists
  refine ⟨ε,d,A₀,p₀,he,lt,hd,hA,hp,?_⟩
  intro N hn ξ R hξ _ h
  have hh := s_pos (I*N)
  have power : h = (s I)^N := pow_mul _ I N
  have sm : h ≤ 1/8 :=
    (s_anti (show I ≤ I*N by simpa using Nat.mul_le_mul_left I hn)).trans sb
  obtain ⟨reg,room,localRoom⟩ := marked_room i hξ
    (mul_pos hξ₀ (Real.rpow_pos_of_pos hh k)) R
  have ad : RootAux.Admissible i.val γ := ⟨i.property.1,i.property.2.le,hγ,hγ'⟩
  obtain ⟨_,_,_,ρ,ip,K,mk,f,rep,_⟩ := marked_shared_kernel.{0} i reg.regular ad
  have real := realize_marked (driver i) μ (b:=reg) ad rep
  refine ⟨power,sm,reg,room,⟨_,_,real⟩,?_⟩
  intro X u sol β w e Q K A hQ hk cap
  have all (j : labels h) := price N hn power reg cap sol localRoom e (H:=1) hQ hk hh j
  have data (j : labels h) :
      let p := seed (probLaw i) Q 1 K (hA.le.trans cap) e hh j
      let B := Push.upper i p.t p.x ε h he hh
      ∃ (Δ : Sample i → State) (S : Set (Sample i)),
        Measurable[Config.F i p.t] Δ ∧ MeasurableSet[Config.F i p.t] S ∧ S ⊆ B.active ∧
        (∀ᵐ z ∂(probLaw i).restrict S, 0 < p.w z ∧ X p.t (B.transform z) = X p.t z + Δ z ∧
          d*h^(k+1/2) ≤ total (Δ z) ∧ total (Δ z) ≤ A*h^(k+1/2) ∧
          Profile p.x k A h (Δ z) (X p.t z)) ∧
        (∀ᵐ z ∂probLaw i, 0 < p.w z → p₀ ≤
          condExp (Config.F i (p.t-h.toNNReal)) (probLaw i) (flag S) z) := by
    obtain ⟨_,Δ,S,mΔ,mS,inc,_,good,gate,_⟩ := all j
    exact ⟨Δ,S,mΔ,mS,inc,good,gate⟩
  choose δ cut hdata using data
  refine ⟨δ,cut,fun j => ?_⟩
  obtain ⟨md,mc,inside,good,gate⟩ := hdata j
  let p := seed (probLaw i) Q 1 K (hA.le.trans cap) e hh j
  exact ⟨Real.coe_toNNReal _ (by have ht : (5:ℝ)/4 ≤ j.val.1 := j.property.1.1; linarith),
    md,p.wm,p.wb,mc,inside,good,gate⟩

#print axioms marked_room
#print axioms physical_marked_tickets
end DS5.Gate09
