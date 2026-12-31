import Unified.ManyLog.Profiles

/-! Access the exact original test requests at a fixed grid. The bounds
are uniform over every displayed index, center and ordinary start. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
open G23.Sampling Unified.Local17.Physical
universe u₁
variable {α γ : ℝ} {w : Windows} {d : Data α γ}
    {p : ℕ → Pair.{u₁} α γ} {e : Errors.{u₁} α γ w}

def LaplaceBound (o : Ordinary.{u₁} α γ) (w : Windows) (v r z y cost : ℝ) :=
  let F := ∫ ω, Real.exp (-(ball (o.lowerAt v ω) y r / z)) ∂o.P
  let F' := ∫ ω, Real.exp (-(ball (o.upperAt v ω) y r / z)) ∂o.P
  F - F' ≤ F * (w.lap*v^(-exponentA α γ)*(o.inc.mass:ℝ)+cost)

def AtGrid (p : ℕ → Pair.{u₁} α γ) (L : List Profile.{u₁+1}) (ε : ℝ) (n : ℕ) :=
  ∀ q ∈ L, ∀ θ : q.Θ, ∀ y, |y| ≤ q.M →
    q.eligible ((p n).coef.ξ / q.s^q.k) (zoom q.s y (p n).coef.A) θ y →
      |q.original (p n).coef.ξ (p n).coef.A θ y / (p n).m| < ε

theorem AtGrid.lap {L : List Profile.{u₁+1}} {ε : ℝ} {n : ℕ}
    (h : AtGrid p L ε n) {v r z M y : ℝ} {hm : 0 ≤ M} {hm' : M ≤ 2}
    {hs : Short.{u₁} α γ w v r z} (hq : lapProfile M hm hm' hs ∈ L) (hy : |y| ≤ M)
    (o : Ordinary.{u₁} α γ) (realizes : o.realizes (p n).coef.ξ (p n).coef.A) :
    LaplaceBound o w v r z y (ε*(p n).m) := by
  have hb := h _ hq o y hy (by
    change o.coef.ξ = (p n).coef.ξ / (1:ℝ)^powerIndex α γ ∧
      zoom 1 y o.coef.A = zoom 1 y (p n).coef.A
    simp [realizes.1,realizes.2])
  change |1 * o.lapErr w v r z y / (p n).m| < ε at hb
  rw [one_mul] at hb
  have er := (div_le_iff₀ (p n).m_pos).mp ((le_abs_self _).trans hb.le)
  let F := ∫ ω, Real.exp (-(ball (o.lowerAt v ω) y r / z)) ∂o.P
  let F' := ∫ ω, Real.exp (-(ball (o.upperAt v ω) y r / z)) ∂o.P
  let b := w.lap*v^(-exponentA α γ)*(o.inc.mass:ℝ)
  change F-F' ≤ F*(b+ε*(p n).m)
  have h0 : 0 ≤ F := integral_nonneg fun _ => (Real.exp_pos _).le
  rcases h0.eq_or_lt with he|hp
  · have h' : 0 ≤ F' := integral_nonneg fun _ => (Real.exp_pos _).le
    rw [← he]
    simpa using h'
  change max 0 ((F-F')/F-b) ≤ _ at er
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp (by linarith only [(le_max_right _ _).trans er])

theorem Small.terminals {N : ℕ} (h : Small p (e.terminals N))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ℕ, 3 ≤ i → i ≤ N →
      ∀ y : ℝ, |y| ≤ 1 → ∀ o : Ordinary.{u₁} α γ,
      o.realizes (p n).coef.ξ (p n).coef.A →
      LaplaceBound o w (ManyLog.h i) (Real.sqrt (ManyLog.h N))
        ((ManyLog.h N)^exponentA α γ) y (ε*(p n).m) := by
  filter_upwards [h ε he] with n hn
  change AtGrid p (e.terminals N) ε n at hn
  intro i hi hN y hy o ho
  have hm : e.terminal N i ∈ e.terminals N := by
    apply List.mem_map.mpr
    exact ⟨i,by simp; omega,rfl⟩
  exact hn.lap (hs:=e.short _ _ _ (by unfold ManyLog.h; positivity)
    (by unfold ManyLog.h; positivity) (by unfold ManyLog.h; positivity))
    (hm:=zero_le_one) (hm':=by norm_num) hm hy o ho

theorem Small.upper {i : ℕ} (h : Small p (e.upper d i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℝ, |y| ≤ 2 → ∀ o : Ordinary.{u₁} α γ,
      o.realizes (p n).coef.ξ (p n).coef.A →
      (∀ l : ℕ, 1 ≤ l → l ≤ w.J d i →
        LaplaceBound o w ((l:ℝ)*w.Δ d i) (w.R*w.r i/4) (w.η d i) y (ε*(p n).m)) ∧
      (∀ l < w.J d i, LaplaceBound o w (2*tau (w.u i)-(l:ℝ)*w.Δ d i)
        (3*w.R*w.r i/4) (w.η d i^2) y (ε*(p n).m)) := by
  filter_upwards [h ε he] with n hn
  change AtGrid p (e.upper d i) ε n at hn
  intro y hy o ho
  have hs := w.step_positive d i
  have hr := w.r0_pos
  have hr' := w.r_pos i
  have hp := w.eta_positive d i
  constructor
  · rintro (_|l) hl hl'
    · omega
    let j : Fin (w.J d i) := ⟨l,hl'⟩
    have hm : e.earlyTest d i j ∈ e.upper d i :=
      List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))
    rw [Nat.cast_succ]
    exact hn.lap (hs:=e.short _ _ _ (by positivity) (by positivity) hp)
      (hm:=by norm_num) (hm':=le_rfl) hm hy o ho
  · intro l hl
    let j : Fin (w.J d i) := ⟨l,hl⟩
    have hm : e.lateTest d i j ∈ e.upper d i :=
      List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))
    exact hn.lap (hs:=e.short _ _ _ (w.last_positive d i l hl) (by positivity) (pow_pos hp _))
      (hm:=by norm_num) (hm':=le_rfl) hm hy o ho

theorem Small.first {i : ℕ} (h : Small p [e.observe i]) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 2 → ∀ o : Ordinary.{u₁} α γ,
      o.realizes ((p n).coef.ξ / (w.u i)^powerIndex α γ) (zoom (w.u i) x (p n).coef.A) →
      o.origin w → w.first*(o.inc.mass:ℝ) - ε*(p n).m ≤ o.firstObs w := by
  filter_upwards [h ε he] with n hn
  intro x hx o hr ho
  have hb := hn (e.observe i) List.mem_cons_self o x hx ⟨hr,ho⟩
  change |1 * o.firstErr w / (p n).m| < ε at hb
  rw [one_mul] at hb
  have er := (div_le_iff₀ (p n).m_pos).mp ((le_abs_self _).trans hb.le)
  unfold Ordinary.firstErr at er
  linarith only [(le_max_right _ _).trans er]

end Unified.ManyLog