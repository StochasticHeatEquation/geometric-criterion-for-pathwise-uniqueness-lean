import Unified.DotTakeover.Zoom.Return
import Unified.Local17.PhysicalMoment
import R5Final

/- The consumer definitions are the unchanged R5 events from L09. -/
open MeasureTheory Set Filter Unified
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Physical (FM powerIndex focus full Law actualLaw centered)
open Group01.SuccessWeights RectangleScreen
open scoped NNReal ENNReal
noncomputable section
namespace Unified.DotTakeover.Zoom
universe v w

def power (Q : Law) (k : ℝ) : RectangleScreen.QLaw := fun b μ => full Q k b μ

theorem box_iff (ν : FM) (L : ℝ) :
    (ν : Measure ℝ) ∈ RectangleScreen.box L ↔ ν ∈ Local18.box L := by
  change (L⁻¹ ≤ HeatStart.evolve ν 1 0 ∧ HeatStart.evolve ν 128 0 ≤ L) ↔ _
  rw [centered,centered]; rfl

theorem ret_eq (Q : Law) (k b L ε : ℝ) (ν : FM) :
    ret (power Q k) b L ε ν = (full Q k b ν).real (inside L ε) := by
  have eq : {μ : FM | L⁻¹ < Localized.heat μ 1 0 ∧ Localized.heat μ 128 0 < L-2*ε} =
      inside L ε := by
    ext μ
    change (L⁻¹ < HeatStart.evolve μ 1 0 ∧ HeatStart.evolve μ 128 0 < L-2*ε) ↔ _
    rw [centered,centered]; rfl
  rw [ret,eq]; rfl

theorem screen_interior {Q : Law} {α γ ρ : ℝ} (a : actualLaw.{w} Q α γ)
    (wide : WideReturn Q (powerIndex α γ) ρ) :
    Interior (power Q (powerIndex α γ)) ρ := by
  obtain ⟨L₀,h⟩ := interior_at a wide (c:=1/32) (by constructor <;> norm_num)
  refine ⟨L₀,fun L hL => ?_⟩
  obtain ⟨_,ε,C,he,hc,hit⟩ := h L hL
  refine ⟨ε,C,1/32,he,hc,by norm_num,fun b hb hu ν hν => ?_⟩
  rw [ret_eq]
  exact hit _ ⟨hb,hu⟩ ν ((box_iff _ _).mp hν)

section
variable {Ω : Type v} {X : Paths.Process Ω} {b k K L θ t x : ℝ} {i : ℕ}

theorem level_eq (X : Paths.Process Ω) (b k L t x : ℝ) (i : ℕ) :
    level X b k L t x i = atBox X b k L t x i := by
  ext z
  exact (box_iff (focus (b^i) k x (X (clock b t i) z)) L).symm

theorem event_eq (X : Paths.Process Ω) (b k L K θ t x : ℝ) (i : ℕ) :
    stepEvent X b k L K θ t x i =
      atBox X b k L t x (i+1) \ failures X b k K θ t x i := by
  have e (n : ℕ) (z : Ω) : read X (b^n) k t x (t-b^i) z = Rtest X b k t x n i z := by
    rw [read,sub_sub_cancel]; rfl
  ext z
  simp only [stepEvent,mem_inter_iff,mem_ofPred_eq,Set.mem_sdiff,failures,miss,
    not_exists,not_and,not_lt,e]; rfl
end

theorem good_scale_transition {Q : Law} {α γ q r M : ℝ}
    (ha : RootAux.Admissible α γ) (hj : α*γ < q) (hq : q < α) (_hr : 0 < r)
    (hm : 0 < M) (short : ShortAt.{v} α γ (α*γ) q M) (boxAt : BoxAt.{v} Q α γ r) :
    GoodScale.{v} (power Q (powerIndex α γ)) α γ (α*γ) q (powerIndex α γ) r := by
  intro b L ε hb hb' hl he p
  let k := powerIndex α γ
  have entry : Entry Q k b L ε r := by
    intro ν hν
    rw [← ret_eq]
    exact p ν ((box_iff _ _).mpr hν)
  obtain ⟨_,qp,cp⟩ := parameters_pos ha hj hq
  obtain ⟨K,hK,budget⟩ := choose_K hb hb' cp hm qp r
  refine ⟨K,hK,fun N _ => ?_⟩
  obtain ⟨ξ₀,R,h₀,_,ret⟩ := level_return ha hb hb' hl he entry boxAt N
  refine ⟨ξ₀,R,h₀,?_⟩
  intro Ω m P ip F fr fc X u d ξ hξ A ord bnd allA hx small μ sol t x ht _ hx' i hi θ E
  let B : Fixed α := ⟨ξ,hξ,A,ord,bnd,allA⟩
  have low := ret (d:=d) B hx small sol t x ht hx' i hi
  rw [level_eq,level_eq] at low
  have h : SchemePath d B.scheme γ μ X u := sol
  obtain ⟨mf,cost⟩ := ancestors short hm qp cp hb hb' hK B h ht x i
  rw [budget] at cost
  let G := atBox X b k L t x (i+1)
  have mg : MeasurableSet[F (clock b t (i+1))] G := atBox_meas (adapted h) hb k L t x _
  have me : MeasurableSet[F (clock b t (i+1))] E := by
    rw [show E = G \ failures X b k K θ t x i from event_eq _ _ _ _ _ _ _ _ _]
    exact mg.diff mf
  have sub : G \ E ⊆ failures X b k K θ t x i := by
    rw [show E = G \ failures X b k K θ t x i from event_eq _ _ _ _ _ _ _ _ _]
    intro z hz
    by_contra n
    exact hz.2 ⟨hz.1,n⟩
  have bound := subtract_cost (F.le _ _ mg) (F.le _ _ me) (cost.mono sub (le_refl _))
  refine ⟨F.le _ _ me,?_⟩
  filter_upwards [low,ae_restrict_of_ae bound] with z g f
  have stronger : 3*b^r ≤ (P[flag E | F (t-b^i).toNNReal]) z := by
    have e : 4*b^r ≤ (P[flag G | F (t-b^i).toNNReal]) z := g
    linarith only [e,f]
  exact (le_mul_of_one_le_left (Real.rpow_nonneg hb.le r) (by norm_num : (1:ℝ) ≤ 3)).trans stronger

theorem screen_scale {Q : QLaw} {α γ j q k r : ℝ} (h : GoodScale.{v} Q α γ j q k r) :
    Scale.{v} Q α γ j q k r := by
  intro b L ε hb hu hl he p
  obtain ⟨K,hK,g⟩ := h b L ε hb hu hl he p
  refine ⟨K,hK,fun μ N hn => ?_⟩
  obtain ⟨ξ₀,R,h₀,ret⟩ := g N hn
  refine ⟨ξ₀,R,h₀,?_⟩
  intro Ω m P ip F fr fc X u d ξ hξ A ord bnd allA hx small sol t x ht ht' hx' i hi
  exact (ret (d:=d) (hξ:=hξ) (ho:=ord) (hbnd:=bnd) (hf:=allA)
    hx small sol t x ht ht' hx' i hi).2

end Unified.DotTakeover.Zoom
