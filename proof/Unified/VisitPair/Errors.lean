import Unified.VisitPair.Original
import Unified.DotTakeover.G23Sampling

/- Ordinary o(1) is uniform at a fixed test. The stronger o(m) is only
taken along a sequence with the paper's diagonal eligibility. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace Unified.VisitPair
open G23.Sampling

universe u w

abbrev Good (Θ : Type u) := ℝ → Set ℝ → Θ → ℝ → Prop
abbrev Err (Θ : Type u) := ℝ → Set ℝ → Θ → ℝ → ℝ

def Small {Θ : Type u} (M : ℝ) (ok : Good Θ) (err : Err Θ) :=
  ∀ ζ : ℝ, 0 < ζ → ∃ η R : ℝ, 0 < η ∧ 0 < R ∧
    ∀ ξ A θ y, 0 < ξ → ξ ≤ η → Icc (-R) R ⊆ A →
      |y| ≤ M → ok ξ A θ y → |err ξ A θ y| ≤ ζ

variable {Θ : Type u} {M : ℝ} {ok : Good Θ} {e d : Err Θ}

theorem Small.scale (h : Small M ok d) {a : ℝ} (ha : 0 < a) :
    Small M ok (fun ξ A θ y => a * d ξ A θ y) := by
  intro ζ hz
  obtain ⟨η,R,hη,hr,H⟩ := h (ζ/a) (div_pos hz ha)
  refine ⟨η,R,hη,hr,?_⟩
  intro ξ A θ y h₀ h₁ h₂ h₃ h₄
  rw [abs_mul, abs_of_pos ha, mul_comm]
  exact (le_div_iff₀ ha).mp (H ξ A θ y h₀ h₁ h₂ h₃ h₄)

theorem Small.add (h : Small M ok e) (k : Small M ok d) :
    Small M ok (fun ξ A θ y => e ξ A θ y + d ξ A θ y) := by
  intro ζ hz
  obtain ⟨η,R,hη,hr,H⟩ := h (ζ/2) (half_pos hz)
  obtain ⟨η',R',hη',hr',H'⟩ := k (ζ/2) (half_pos hz)
  refine ⟨min η η',max R R',lt_min hη hη',hr.trans_le (le_max_left _ _),?_⟩
  intro ξ A θ y h₀ h₁ h₂ h₃ h₄
  have v : Within (min η η') (max R R') ξ A := ⟨h₀,h₁,h₂⟩
  have a := v.weaken (min_le_left _ _) (le_max_left _ _)
  have b := v.weaken (min_le_right _ _) (le_max_right _ _)
  exact (abs_add_le _ _).trans ((add_le_add
    (H ξ A θ y h₀ a.2.1 a.2.2 h₃ h₄) (H' ξ A θ y h₀ b.2.1 b.2.2 h₃ h₄)).trans_eq
      (add_halves ζ))

/-- Use conversion factor one for the normalized estimate. Use weight u k
as the factor when a request is recorded in physical mass units. -/
def profile (s k a : ℝ) (hs : 0 < s) (ha : 0 < a) (hm : 0 ≤ M)
    (h : Small M ok d) : Profile.{u} where
  Θ := Θ
  k := k
  s := s
  s_pos := hs
  c := a
  c_pos := ha
  M := M
  M_nonneg := hm
  eligible := ok
  error := d
  small := h

theorem first_small (h : Small M ok d) {c : ℝ} (hc : 0 < c) :
    Small M ok (fun ξ A θ y => firstError c (d ξ A θ y)) :=
  h.scale (mul_pos (exp_pos 1) hc)

theorem second_small (h : Small M ok e) (k : Small M ok d)
    {η : ℝ} (ht : 0 < η) (K : ℝ) :
    Small M ok (fun ξ A θ y => secondError K η (e ξ A θ y) (d ξ A θ y)) :=
  (h.add (k.scale (show 0 < 2 * exp (-K) by positivity))).scale ht

def Eligible (q : Profile.{u}) (ξ : ℝ) (A : Set ℝ) (θ : q.Θ) (y : ℝ) :=
  |y| ≤ q.M ∧ q.eligible (ξ / q.s ^ q.k) (zoom q.s y A) θ y

def Majorant (q : Profile.{u}) (ξ : ℕ → ℝ) (A : ℕ → Set ℝ) (m e : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ e n) ∧ Tendsto (fun n => e n / m n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ θ y, Eligible q (ξ n) (A n) θ y →
      |q.original (ξ n) (A n) θ y| ≤ e n

theorem envelope (q : Profile.{u}) (ξ : ℕ → ℝ) (A : ℕ → Set ℝ) (m : ℕ → ℝ)
    (hm : ∀ n, 0 < m n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ y, Eligible q (ξ n) (A n) θ y →
      |q.original (ξ n) (A n) θ y / m n| < ε) :
    ∃ e, Majorant q ξ A m e := by
  let S (n : ℕ) := insert (0:ℝ)
    {r | ∃ θ y, Eligible q (ξ n) (A n) θ y ∧ r = |q.original (ξ n) (A n) θ y|}
  let E (n : ℕ) := max 0 (sSup (S n))
  have hn (n) : 0 ≤ E n := le_max_left _ _
  have bd (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, ∀ r ∈ S n, r ≤ ε * m n := by
    filter_upwards [h ε he] with n h₀
    intro r hr
    rcases hr with h₁ | ⟨θ,y,hg,h₁⟩
    · rw [h₁]
      exact (mul_pos he (hm n)).le
    · rw [h₁]
      have ha := h₀ θ y hg
      rw [abs_div,abs_of_pos (hm n)] at ha
      exact ((div_lt_iff₀ (hm n)).mp ha).le
  refine ⟨E,hn,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [bd (ε/2) (half_pos he)] with n hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hn n) (hm n).le)]
    refine ((div_le_iff₀ (hm n)).mpr ?_).trans_lt (half_lt_self he)
    exact max_le (mul_pos (half_pos he) (hm n)).le (csSup_le ⟨0,Or.inl rfl⟩ hb)
  · filter_upwards [bd 1 zero_lt_one] with n hb
    intro θ y hy
    have bounded : BddAbove (S n) := ⟨1 * m n, hb⟩
    exact (le_csSup bounded (show |q.original (ξ n) (A n) θ y| ∈ S n from
      Or.inr ⟨θ,y,hy,rfl⟩)).trans (le_max_right _ _)

/-- One choice works on every prescribed list, including all requested
(v,η) and all bounded translates. The envelope belongs to each fixed request. -/
theorem visit_diagonal (L : ℕ → List Profile.{u}) {Ω : ℕ → Type w}
    (C : ChoiceData Ω) :
    ∃ a : ∀ n, Ω n,
      (∀ n, Within (rate n) ((n : ℝ)+1) (C.ξ n (a n)) (C.active n (a n))) ∧
      ∀ p, ∀ q ∈ L p, ∃ e, Majorant q (fun n => C.ξ n (a n))
        (fun n => C.active n (a n)) (fun n => C.mass n (a n)) e := by
  obtain ⟨a,ha,h⟩ := sampling_error_diagonal L C
  refine ⟨a,ha,?_⟩
  intro p q hq
  apply envelope q _ _ _ (fun n => (C.pos n).trans_le (C.lower n (a n)))
  intro ε he
  filter_upwards [h p ε he] with n hn
  exact fun θ y hy => hn q hq θ y hy.1 hy.2

end Unified.VisitPair
