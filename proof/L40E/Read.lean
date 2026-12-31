import L40E.Window
import SHEUnified.R2.CutInputValue
import SHEUnified.R2.FreeTestComposition
import Unified.Theory10.BandSource
import Unified.Theory10.Realized
import L43.Mover

/-! Closed and strict deterministic state tests on a translated table. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43.FiniteTable
open Unified Unified.Theory10 Unified.Conv SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1400000
local notation "Time" => WithTop ℝ≥0
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {n : ℕ} {T l h s : ℝ≥0} {P : Measure Ω}
  {φ : ℝ → ℝ} {B : ℝ}

/-- A sum over the masked absolute table becomes a sum over the relative
table. A missing mark is never read. The codomain can also be an L² space. -/
theorem after_sum {E : Type*} [AddCommMonoid E] (l h : ℝ≥0)
    (I : Inserts F n) (ω : Ω) (f g : Time → FM → E)
    (empty : ∀ r, f r 0 = 0)
    (late : ∀ r, ((l+h : ℝ≥0) : Time) < r → ∀ μ, f r μ = 0)
    (absent : ∀ μ, g ⊤ μ = 0)
    (active : ∀ t : ℝ≥0, 0 < t → t ≤ h → ∀ μ, f ((l+t : ℝ≥0) : Time) μ = g (t : Time) μ) :
    (∑ i, f ((afterInserts l I).time i ω) ((afterInserts l I).mass i ω)) =
      ∑ i, g ((window l h I).time i ω) ((window l h I).mass i ω) := by
  apply Finset.sum_congr rfl
  intro i _
  change f (I.time i ω) ({w | (l : Time) < I.time i w}.indicator (I.mass i) ω) =
    g (tick l h (I.time i ω)) (I.mass i ω)
  rcases slots l h (I.time i ω) with ⟨he,e⟩|⟨t,ht,th,eq,e⟩|⟨hl,e⟩
  · rw [indicator_of_notMem (show ω ∉ {w | (l : Time) < I.time i w} from he.not_gt),
      empty,e,absent]
  · have gt : (l : Time) < I.time i ω :=
      (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right l ht)).trans_eq eq
    rw [indicator_of_mem (show ω ∈ {w | (l : Time) < I.time i w} from gt),e,← eq]
    exact active t ht th _
  rw [late _ hl,e,absent]

theorem mass_shift (l t s : ℝ≥0) (μ : FM) (φ : ℝ → ℝ) :
    massRead (heatTest (l+s) φ) (l+t) μ = massRead (heatTest s φ) t μ := by
  unfold massRead
  exact integral_congr_ae (ae_of_all _ fun y => heat_translate l t s y φ)

theorem read_after (l : ℝ≥0) (hs : s ≤ h) (I : Inserts F n) (ω : Ω) (φ : ℝ → ℝ) :
    impulseRead (l+s) (afterInserts l I) (impulseTest (heatTest (l+s) φ)) ω =
      impulseRead s (window l h I) (impulseTest (heatTest s φ)) ω := by
  let f := fun (r : Time) (μ : FM) => if r ≤ ((l+s : ℝ≥0) : Time)
    then impulseTest (heatTest (l+s) φ) r μ else 0
  let g := fun (r : Time) (μ : FM) => if r ≤ (s : Time)
    then impulseTest (heatTest s φ) r μ else 0
  refine after_sum l h I ω f g ?_ ?_ ?_ ?_
  · intro r
    simp [f,impulseTest,massRead]
  · intro r hr μ
    have le := WithTop.coe_le_coe.mpr (add_le_add_right hs l)
    exact ite_eq_right (le.trans_lt hr).not_ge
  · intro μ
    exact ite_eq_right (WithTop.coe_lt_top s).not_ge
  intro t _ _ μ
  simp only [f,g,WithTop.coe_le_coe,add_le_add_iff_left,impulseTest,untop,mass_shift]

/-- The past is closed even at zero. In particular, s = 0 is allowed. -/
theorem closed (l : ℝ≥0) (hs : s ≤ h) (ξ : Ω → FM) (I : Inserts F n)
    (hm : Measurable φ) (hb : ∀ y, ‖φ y‖ ≤ B) (ω : Ω) :
    insertStart (l+s) (heatTest (l+s)) ξ I φ ω =
      insertStart l (heatTest l) ξ I (fun y => heatTest (l+s) φ (l,y)) ω +
      impulseRead s (window l h I) (impulseTest (heatTest s φ)) ω := by
  let ψ := fun y => heatTest (l+s) φ (l,y)
  have hl : l ≤ l+s := le_self_add
  have comp (z : ℝ≥0 × ℝ) (hz : z.1 ≤ l) :
      heatTest (l+s) φ z = heatTest l ψ z :=
    (free_test_composition hl hm hb hz z.2).symm
  have first : startRead ξ (heatTest (l+s) φ) ω = startRead ξ (heatTest l ψ) ω :=
    cut_mass_value comp (ξ ω) bot_le
  have past_read := cut_impulse_value I ω hl (k := heatTest (l+s) φ) comp
    (fun _ _ => rfl)
  simp only [insertStart,Pi.add_apply]
  rw [first,past_read,read_after l hs I ω φ,add_assoc]

/-- Exactly the deterministic premise he of free_state_subtract. -/
theorem closed_ae (P : Measure Ω) (l : ℝ≥0) (hs : s ≤ h) (ξ : Ω → FM) (I : Inserts F n) :
    ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ y, ‖φ y‖ ≤ B) →
      insertStart (l+s) (heatTest (l+s)) ξ I φ =ᵐ[P]
        insertStart l (heatTest l) ξ I (fun y => heatTest (l+s) φ (l,y)) +
        impulseRead s (window l h I) (impulseTest (heatTest s φ)) :=
  fun _ hm _ hb => ae_of_all _ (closed l hs ξ I hm hb)

theorem restart_read (l : ℝ≥0) (hs : s ≤ h) (Y : Ω → FM) (I : Inserts F n)
    (φ : ℝ → ℝ) (ω : Ω) :
    massRead (heatTest (l+s) φ) l (Y ω) +
        impulseRead (l+s) (afterInserts l I) (impulseTest (heatTest (l+s) φ)) ω =
      insertStart s (heatTest s) Y (window l h I) φ ω := by
  rw [read_after l hs]
  have eq := mass_shift l 0 s (Y ω) φ
  rw [add_zero] at eq
  rw [eq]
  rfl

/-- For a strictly positive relative time, omit the terminal batch at that
time but keep the complete batch at the cut in the past state. -/
theorem strict (l : ℝ≥0) (hp : 0 < s) (hs : s ≤ h) (ξ : Ω → FM) (I : Inserts F n)
    (hm : Measurable φ) (hb : ∀ y, ‖φ y‖ ≤ B) (ω : Ω) :
    priorStart (l+s) (heatTest (l+s)) ξ I φ ω =
      insertStart l (heatTest l) ξ I (fun y => heatTest (l+s) φ (l,y)) ω +
      priorStart s (heatTest s) 0 (window l h I) φ ω := by
  let ψ := fun y => heatTest (l+s) φ (l,y)
  have hl := lt_add_of_pos_right l hp
  have comp (z : ℝ≥0 × ℝ) (hz : z.1 ≤ l) :
      heatTest (l+s) φ z = heatTest l ψ z :=
    (free_test_composition hl.le hm hb hz z.2).symm
  have first : startRead ξ (heatTest (l+s) φ) ω = startRead ξ (heatTest l ψ) ω :=
    cut_mass_value comp (ξ ω) bot_le
  have hz : startRead (0 : Ω → FM) (heatTest s φ) ω = 0 := by simp [startRead,massRead]
  simp only [priorStart,insertStart,Pi.add_apply,impulseRead,hz,zero_add]
  rw [first,add_assoc,← Finset.sum_add_distrib]
  refine congrArg (startRead ξ (heatTest l ψ) ω + ·) ?_
  apply Finset.sum_congr rfl
  intro i _
  change _ = _ + (if tick l h (I.time i ω) < (s : Time) then
    impulseTest (heatTest s φ) (tick l h (I.time i ω)) (I.mass i ω) else 0)
  rcases slots l h (I.time i ω) with ⟨he,e⟩|⟨t,ht,_,eq,e⟩|⟨hu,e⟩
  · have hr : (I.time i ω).untopA ≤ l :=
      WithTop.coe_le_coe.mp ((coe_of_le he).le.trans he)
    rw [ite_eq_left (he.trans_lt (WithTop.coe_lt_coe.mpr hl)),ite_eq_left he,e,
      ite_eq_right (not_lt_of_ge le_top),add_zero]
    exact cut_mass_value comp _ hr
  · rw [e,← eq]
    have hn : ¬ l+t ≤ l := (lt_add_of_pos_right l ht).not_ge
    simp only [WithTop.coe_lt_coe,WithTop.coe_le_coe,add_lt_add_iff_left,hn,
      ite_false,zero_add,impulseTest,untop,mass_shift]
  have le := WithTop.coe_le_coe.mpr (add_le_add_right hs l)
  have late := le.trans_lt hu
  rw [ite_eq_right late.not_gt,ite_eq_right ((WithTop.coe_lt_coe.mpr hl).trans late).not_ge,e,
    ite_eq_right (not_lt_of_ge le_top),add_zero]

end Unified.Theory11.Restart43.FiniteTable
