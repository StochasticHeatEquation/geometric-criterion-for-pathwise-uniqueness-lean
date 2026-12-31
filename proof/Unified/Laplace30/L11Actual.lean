import Unified.Laplace30.L11Projection

/-! Both branches of the actual regularization theorem, L11. There is
no remaining compactness, uniformity, heat or spectral premise in
compact_loss_production. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical DotIntegrals.Regularization
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000

theorem white_passage {γ : ℝ} (ok : RootAux.Admissible 2 γ) :
    Passage11.{u,u} 2 γ := by
  intro T ht r P hv hs φ hφ μ ν hμ
  choose q W hW he using fun n => white_terminal (hs (φ n)) (μ n)
  have heq (n) (i : Fin 1) : ClockRoot.WhiteEquation (W n) (r (φ n)).scheme γ (μ n)
      ((q n).Y i) ((q n).v i) := by
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hW n
  obtain ⟨ψ,S,B,v,Z,hψ,hZ,_,h⟩ :=
    (regularization_limit_white (r := q) (ν := fun n _ => μ n) (μ := fun _ => ν)
      ok (hv.regime ok hφ) (fun _ => hμ) W heq).2 id strictMono_id
  obtain ⟨hd,heq'⟩ := hZ 0
  have hp : WhitePath B .power γ ν (Z 0) (v 0) := ⟨⟨ok.power,ok.sub⟩,hd,heq'⟩
  refine ⟨ψ,hψ,S.Ω,S.m,S.P,S.prob,S.ℱ,S.complete,S.rc,.white B,Z 0,v 0,hp,?_⟩
  intro ip iq
  have hh := all_slices_state (q := fun n => q (ψ n)) (S := S) (Z := Z) h ht
  refine hh.tendsto.congr' (Eventually.of_forall fun n => ?_)
  apply Subtype.ext
  exact (he (ψ n)).symm

theorem jump_passage (δ : Stable.Index) {γ : ℝ} (ok : RootAux.Admissible δ.val γ) :
    Passage11.{u,u} δ.val γ := by
  intro T ht r P hv hs φ hφ μ ν hμ
  choose q N hN he using fun n => marked_terminal δ (hs (φ n)) (μ n)
  have heq (n) (i : Fin 1) : ClockRoot.MarkedEquation (N n) (r (φ n)).scheme γ (μ n)
      ((q n).Y i) ((q n).v i) := by
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hN n
  obtain ⟨ψ,S,B,v,Z,hψ,hZ,_,h⟩ :=
    (regularization_limit_jump (r := q) (ν := fun n _ => μ n) (μ := fun _ => ν)
      ok (hv.regime ok hφ) (fun _ => hμ) N heq).2 id strictMono_id
  obtain ⟨hd,heq'⟩ := hZ 0
  have hp : MarkedPath B .power γ ν (Z 0) (v 0) := ⟨⟨ok.power,ok.sub⟩,hd,heq'⟩
  refine ⟨ψ,hψ,S.Ω,S.m,S.P,S.prob,S.ℱ,S.complete,S.rc,.marked B,Z 0,v 0,hp,?_⟩
  intro ip iq
  have hh := all_slices_state (q := fun n => q (ψ n)) (S := S) (Z := Z) h ht
  refine hh.tendsto.congr' (Eventually.of_forall fun n => ?_)
  apply Subtype.ext
  exact (he (ψ n)).symm

theorem passage11_production {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    Passage11.{u,u} α γ := by
  rcases ha.2.eq_or_lt with e | h
  · subst α
    exact white_passage ⟨ha.1,ha.2,hg.1,hg.2⟩
  · exact jump_passage ⟨α,ha.1,h⟩ ⟨ha.1,ha.2,hg.1,hg.2⟩

theorem compact_loss_production {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (r : ℕ → Regularization α) (P : ℕ → Terminal), Vanishing r →
      (∀ n, SchemeTerminal.{u} (r n) γ T (P n)) →
      ∀ K : Set ℝ, IsCompact K → ∀ L ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ μ : State, μ Kᶜ = 0 →
          mass μ ≤ (T:ℝ) ^ (powerIndex α γ + 1/2) → ∀ f, Test f L →
          1 - value (P n) f μ ≤ C * (T:ℝ) ^ (-(powerIndex α γ + 1/2)) * mass μ + ε :=
  actual_compact_loss ha hg (passage11_production.{u} ha hg)

end Unified.Laplace30
