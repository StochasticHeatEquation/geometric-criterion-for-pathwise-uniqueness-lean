import L36Slab

/- Reuse L37's selected sequence. No second selection is performed.
The error profile is evaluated on every eligible Trial under the same input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair.ToMany
open Local16
open Local17.Physical (powerIndex)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right

universe w
variable {α γ : ℝ} {W : ManyLog.Windows} {e : ManyLog.Errors.{w} α γ W}
    {p : ℕ → ManyLog.Pair.{w} α γ} {i : ℕ}

theorem recover_first (e : ManyLog.Errors.{w} α γ W) :
    FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ := by
  intro ζ hζ
  obtain ⟨δ,R,hδ,hR,g⟩ := e.first ζ hζ
  refine ⟨δ,R,hδ,hR,?_⟩
  intro t ht hμ
  have z := g (ordinary t) ht ⟨⟨t.supp,t.size⟩,hμ⟩
  change |(ordinary t).firstErr W| ≤ ζ at z
  rw [ManyLog.Ordinary.firstErr,first_eq] at z
  apply sub_le_comm.mp
  exact (le_max_right _ _).trans ((le_abs_self _).trans z)

theorem selected_error (small : ManyLog.Small p [e.observe i]) :
    ∃ err, Majorant (FirstWindow.requestOne.{w,w+1} (recover_first e)
      (powerIndex α γ) (W.u i) 2 1 (W.u_pos i) (by norm_num) zero_lt_one)
      (fun n => (p n).coef.ξ) (fun n => (p n).coef.A) (fun n => (p n).m) err := by
  apply envelope _ _ _ _ (fun n => (p n).m_pos)
  intro ε hε
  filter_upwards [small ε hε] with n hn
  intro θ x hel
  rcases hel with ⟨hx,t,hξ,hA,hμ,hθ⟩
  have ho : (ordinary t).origin W := ⟨⟨t.supp,t.size⟩,hμ⟩
  have z := hn (e.observe i) List.mem_cons_self (ordinary t) x hx ⟨⟨hξ,hA⟩,ho⟩
  change |1 * (ordinary t).firstErr W / (p n).m| < ε at z
  rw [ManyLog.Ordinary.firstErr,first_eq] at z
  change |1 * θ.down / (p n).m| < ε
  rw [hθ]
  exact z

theorem first_below (tail : ManyLog.MaxSmall p) (small : ManyLog.Small p [e.observe i]) :
    ManyLog.Below (fun n => W.first * W.ancestor (p n) i) (fun n => W.firstMass (p n) i) := by
  obtain ⟨err,herr⟩ := selected_error (e:=e) (i:=i) small
  have hmass : (fun n => total (p n).inc) = (fun n => (p n).m) :=
    funext fun n => original_mass (p n)
  rw [← hmass] at herr
  have pos (n : ℕ) : 0 < total (p n).inc := by
    rw [original_mass]
    exact (p n).m_pos
  have ht : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      (Q (p n).P (p n).X (p n).Y (total (p n).inc)).real
        (exceed (p n).X (p n).Y δ)) atTop (𝓝 0) := by
    simp only [original_mass]
    exact tail
  have hh : ManyLog.h i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hu : W.u i ≤ ManyLog.h i := by
    have hd : 1 ≤ W.D := by linarith [W.H_large,W.D_large]
    exact div_le_self (by unfold ManyLog.h; positivity) hd
  obtain ⟨_,_,_,r,_,hr,h⟩ := biased_from_majorant
    (Ω:=fun n => (p n).Ω) (ms:=fun n => (p n).space)
    (P:=fun n => (p n).P) (F:=fun n => (p n).F)
    (d:=fun n => (p n).input) (b:=fun n => (p n).coef)
    (μ:=fun n => (p n).base) (ν:=fun n => (p n).inc)
    (X:=fun n => (p n).X) (Y:=fun n => (p n).Y)
    (v:=fun n => (p n).x) (v':=fun n => (p n).y) (win:=recover_first e)
    (fun n => (p n).upper) (fun n => (p n).lower) pos (W.u_pos i) hu hh
    (show powerIndex α γ = powerIndex α γ from rfl)
    W.H_large W.first_pos W.C₀_pos herr ht
  refine ⟨r,hr,?_⟩
  filter_upwards [h] with n hn
  rw [ancestor_eq,first_mass_eq]
  rw [original_mass] at hn
  exact hn

/-- This has exactly the First type requested by ManyLog.many_fixed.
The bound holds for every fixed i, hence also eventually in i. -/
theorem first (d : ManyLog.Data α γ) (W : ManyLog.Windows) (e : ManyLog.Errors.{w} α γ W) :
    ManyLog.First d W e W.first := by
  apply Eventually.of_forall
  intro i p K _ tail small
  exact first_below (e:=e) (i:=i) tail small

end Unified.VisitPair.ToMany
