import Unified.Laplace30.SchemeShort

/-! Uniformity in bounded moving origins, without selecting one
subsequence per origin. The transformed law is assumed to be a real
solution in the new units. No scaling law for noise is postulated here. -/
open MeasureTheory Filter Set Real
open Unified.Local17.Physical
open scoped NNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u v

theorem uniform_over_shifts {B : ℝ} (hB : 0 ≤ B) (p : ℕ → ℝ → Prop)
    (h : ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ B) → ∀ᶠ n in atTop, p n (b n)) :
    ∀ᶠ n in atTop, ∀ y : ℝ, |y| ≤ B → p n y := by
  classical
  have sel (n : ℕ) : ∃ y : ℝ, |y| ≤ B ∧ (p n y → ∀ z : ℝ, |z| ≤ B → p n z) := by
    by_cases e : ∀ z : ℝ, |z| ≤ B → p n z
    · exact ⟨0,by simpa using hB,fun _ => e⟩
    · push Not at e
      obtain ⟨z,hz,hn⟩ := e
      exact ⟨z,hz,fun q => (hn q).elim⟩
  choose b hb hb' using sel
  exact (h b hb).mono fun n hn => hb' n hn

theorem Vanishing.affine {α : ℝ} {r q : ℕ → Regularization α} (h : Vanishing r)
    {a c B : ℝ} {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ B)
    (hξ : ∀ n, (q n).ξ = a * (r n).ξ)
    (hd : ∀ n x, c*x + b n ∈ (r n).D → x ∈ (q n).D) : Vanishing q := by
  constructor
  · simp_rw [hξ]
    simpa using h.1.const_mul a
  · intro E hE
    obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hE
    let N := |c| * M+B
    filter_upwards [h.2 (Icc (-N) N) isCompact_Icc.isBounded] with n hn
    intro x hx
    have hx' := hM hx
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx'
    apply hd n x
    apply hn
    apply abs_le.mp
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx' (abs_nonneg c)) (hb n)

theorem short_laplace_moving_origins {α γ : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (limit : Passage11.{u,v} α γ) (mesh : Passage22.{u} ha hg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (r : ℕ → Regularization α) (q : ℕ → ℝ → Regularization α)
        (P : ℕ → ℝ → Terminal), Vanishing r →
      ∀ a c B : ℝ, 0 < a → 0 < c → 0 ≤ B →
      (∀ n b, |b| ≤ B → (q n b).ξ = a * (r n).ξ) →
      (∀ n b, |b| ≤ B → ∀ x, c*x+b ∈ (r n).D → x ∈ (q n b).D) →
      (∀ n b, |b| ≤ B → SchemeTerminal.{u} (q n b) γ T (P n b)) →
      ∀ f L, Test f L → UniformDecay {f} →
      ∀ A d M : ℝ, 0 < A → 0 < d →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ b : ℝ, |b| ≤ B →
      ∀ z : ℝ, |z| ≤ M → ∀ μ ν, let g := fun x => A * f (d*(x-z))
      0 ≤ delta (P n b) g μ ν ∧ delta (P n b) g μ ν ≤ value (P n b) g μ *
        (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,H⟩ := actual_short_laplace ha hg limit mesh
  refine ⟨C,hC,?_⟩
  intro T ht r q P hv a c B _ _ hB hξ hD hs f L hf hd A d M hA hd' ε hε
  let S := {g | ∃ z : ℝ, |z| ≤ M ∧ g = fun x => A * f (d*(x-z))}
  obtain ⟨hS,hdec⟩ := scaled_translate_decay (B := M) hf hd hA hd'
  apply uniform_over_shifts hB
  intro b hb
  have hv' : Vanishing (fun n => q n (b n)) :=
    hv.affine (a := a) (c := c) hb (fun n => hξ n _ (hb n)) (fun n => hD n _ (hb n))
  filter_upwards [H T ht _ (fun n => P n (b n)) hv' (fun n => hs n _ (hb n))
    S (A*L) hS hdec ε hε] with n hn
  intro z hz μ ν
  exact hn _ ⟨z,hz,rfl⟩ μ ν

end Unified.Laplace30
