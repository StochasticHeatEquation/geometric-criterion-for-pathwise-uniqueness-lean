import Unified.DotTakeover.Zoom.Ambient
import Unified.DotTakeover.Zoom.Marginal
import Unified.DotTakeover.Zoom.RealShort
import Unified.Local17.WeakRealization

noncomputable section
open MeasureTheory Set Filter Unified
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Physical (FM powerIndex focus focus_meas full Law actualLaw
  white_exists_all jump_exists_all)
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v w

theorem terminal_limits {α γ : ℝ} (ha : RootAux.Admissible α γ) : TerminalLimits α γ := by
  constructor
  · intro h b hb
    subst α
    exact white_marginal ha hb.2
  intro δ h b hb
  subst α
  exact marked_marginal ha hb.2

/-- The original closed time interval, including both endpoints. -/
def success {Ω : Type*} (X : Paths.Process Ω) (b k L K c q t x : ℝ) (i : ℕ) : Set Ω :=
  level X b k L t x (i+1) ∩ {z | ∀ n ≤ i, ∀ v ∈ Icc (t-b^i) (t-b^(i+1)),
    |read X (b^n) k t x v z - read X (b^n) k t x (t-b^i) z| /
      (1 + read X (b^n) k t x (t-b^i) z) ≤ K*b^(c*((i-n:ℕ):ℝ)/(2*q))}

theorem success_eq {Ω : Type*} (X : Paths.Process Ω) {b : ℝ} (hb : 0 < b)
    (k L K c q t x : ℝ) (i : ℕ) :
    success X b k L K c q t x i =
      level X b k L t x (i+1) \ failures X b k K (b^(c/(2*q))) t x i := by
  ext z
  simp only [success,mem_inter_iff,mem_ofPred_eq,Set.mem_sdiff,failures,miss,
    not_exists,not_and,not_lt,paper_threshold hb]

theorem good_scale_transition_original {Q : Law} {α γ q r : ℝ} (law : actualLaw.{w} Q α γ)
    (ha : RootAux.Admissible α γ) (hj : α*γ < q) (hq : q < α) (hr : 0 < r) :
    let k := powerIndex α γ
    let c := c₀ α (α*γ) q
    ∀ b L ε : ℝ, 0 < b → b < 1 → 0 < L → 0 < ε →
    (∀ ν ∈ Local18.box (2*L), 8*b^r ≤ (full Q k b ν).real (inside L ε)) →
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {d : ClockRoot.Driver P F α} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
        (B : Fixed α), B.ξ ≤ ξ → Icc (-R) R ⊆ B.A →
        SchemePath d B.scheme γ μ X u → ∀ t x : ℝ, 1 ≤ t → t ≤ 2 → |x| ≤ 1 → ∀ i < N,
          let E := success X b k L K c q t x i
          MeasurableSet[F ((t-b^(i+1)).toNNReal)] E ∧
          ∀ᵐ z ∂P.restrict (level X b k L t x i),
            b^r ≤ (P[flag E | F ((t-b^i).toNNReal)]) z := by
  intro k c b L ε hb hb' hl he entry
  obtain ⟨M,hm,short⟩ := short_actual.{v} ha hj hq
  have boxAt : BoxAt.{v} Q α γ r := box_at_of_limit law ha hr (terminal_limits ha)
  obtain ⟨_,qp,cp⟩ := parameters_pos ha hj hq
  obtain ⟨K,hK,budget⟩ := choose_K hb hb' cp hm qp r
  refine ⟨K,hK,fun N _ => ?_⟩
  obtain ⟨ξ,R,hξ,hR,ret⟩ := level_return ha hb hb' hl he entry boxAt N
  refine ⟨ξ,R,hξ,hR,?_⟩
  intro Ω m P ip F fr fc d μ X u B small wide sol t x ht _ hx i hi E
  have low := ret (d:=d) B small wide sol t x ht hx i hi
  obtain ⟨mf,cost⟩ := ancestors short hm qp cp hb hb' hK B sol ht x i
  rw [budget] at cost
  let G := level X b k L t x (i+1)
  let D := failures X b k K (b^(c/(2*q))) t x i
  have mg : MeasurableSet[F ((t-b^(i+1)).toNNReal)] G :=
    ((focus_meas (b^(i+1)) k x).comp (adapted sol ((t-b^(i+1)).toNNReal))) (box_meas L)
  have eq : E = G \ D := success_eq X hb k L K c q t x i
  have me : MeasurableSet[F ((t-b^(i+1)).toNNReal)] E := by
    rw [eq]
    exact mg.diff mf
  have sub : G \ E ⊆ D := by
    rw [eq]
    intro z hz
    by_contra n
    exact hz.2 ⟨hz.1,n⟩
  have bound := subtract_cost (F.le _ _ mg) (F.le _ _ me) (cost.mono sub (le_refl _))
  refine ⟨me,?_⟩
  filter_upwards [low,ae_restrict_of_ae bound] with z g f
  have stronger : 3*b^r ≤ (P[flag E | F ((t-b^i).toNNReal)]) z := by
    have e : 4*b^r ≤ (P[flag G | F ((t-b^i).toNNReal)]) z := g
    linarith only [e,f]
  exact (le_mul_of_one_le_left (Real.rpow_nonneg hb.le r) (by norm_num : (1:ℝ) ≤ 3)).trans stronger

end Unified.DotTakeover.Zoom
