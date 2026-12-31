import L36Visits.Modified

/- One nonnegative error on an arbitrary finite set of slots and a
bounded set of centers. It is the supremum of the actual shortfalls
over all qualifying trials, including the empty list and mass zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open Local16
open Local17.Physical (powerIndex)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w j i
variable {α γ H C₂ c C R B U : ℝ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

open G23.Sampling (zoom zoom_contains)
open Laplace30 (Vanishing Regularization)

namespace UniformVisit
variable {S : Set Slot} {u M : ℝ}

def claims (t : Trial.{w} α γ) (H C₂ c C R B U : ℝ) (S : Set Slot) (e : ℝ) :=
  (heat (2*H+4) 0 t.μ ≤ C₂ → c * total t.ν - e ≤ firstObs t.P t.X t.Y H C c) ∧
    ∀ v ∈ S, heat H 0 t.μ ≤ C →
      B*v.2.val*total t.ν - e ≤ secondObs t.P t.X t.Y v.1.val R U v.2.val

def errors (α γ H C₂ c C R B U : ℝ) (S : Set Slot)
    (u M : ℝ) (r : Regularization α) : Set ℝ :=
  {z | z = 0 ∨ ∃ (x : ℝ) (t : Trial.{w} α γ), |x| ≤ M ∧
    t.b.ξ = r.ξ/u^powerIndex α γ ∧ t.b.A = zoom u x r.D ∧
    ((heat (2*H+4) 0 t.μ ≤ C₂ ∧ z = c*total t.ν - firstObs t.P t.X t.Y H C c) ∨
     ∃ v ∈ S, heat H 0 t.μ ≤ C ∧
       z = B*v.2.val*total t.ν - secondObs t.P t.X t.Y v.1.val R U v.2.val)}

theorem error_bounds {r : Regularization α} {d : ℝ} (hd : 0 ≤ d)
    (step : ∀ (x : ℝ) (t : Trial.{w} α γ), |x| ≤ M →
      t.b.ξ = r.ξ/u^powerIndex α γ → t.b.A = zoom u x r.D →
      claims t H C₂ c C R B U S d) :
    ∀ z ∈ errors.{w} α γ H C₂ c C R B U S u M r, z ≤ d := by
  rintro z (rfl|⟨x,t,hx,hξ,hA,h⟩)
  · exact hd
  rcases h with ⟨hm,rfl⟩ | ⟨v,hv,hm,rfl⟩
  · exact sub_le_comm.mp ((step x t hx hξ hA).1 hm)
  · exact sub_le_comm.mp ((step x t hx hξ hA).2 v hv hm)

theorem global_bound (hc : 0 < c) (hb : 0 < B) (r : Regularization α) :
    BddAbove (errors.{w} α γ H C₂ c C R B U S u M r) := by
  refine ⟨max c B,error_bounds (hc.le.trans (le_max_left _ _)) ?_⟩
  intro _ t _ _ _
  have p := pair_of_paths (b:=t.b) t.x t.y
  have h (s : ℝ≥0) (D : Set ℝ) (E : Set t.Ω) : 0 ≤ ∫ ω in E, Z t.X t.Y s D ω ∂t.P := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae p.ord] with ω hω
    exact (diff_bounds (hω s) D).1
  constructor
  · intro _
    exact (sub_nonpos.mpr ((mul_le_of_le_one_right hc.le t.size).trans
      (le_max_left _ _))).trans (h _ _ _)
  intro v _ _
  have a := mul_le_of_le_one_right hb.le v.2.property.2
  have g := mul_le_of_le_one_right (mul_nonneg hb.le v.2.property.1.le) t.size
  exact (sub_nonpos.mpr (g.trans (a.trans (le_max_right _ _)))).trans (h _ _ _)

theorem all_at_once (hc : 0 < c) (hb : 0 < B) (r : Regularization α)
    (x : ℝ) (t : Trial.{w} α γ) (hx : |x| ≤ M)
    (hξ : t.b.ξ = r.ξ/u^powerIndex α γ) (hA : t.b.A = zoom u x r.D) :
    claims t H C₂ c C R B U S (sSup (errors.{w} α γ H C₂ c C R B U S u M r)) := by
  constructor
  · intro hm
    exact sub_le_comm.mp (le_csSup (global_bound hc hb r)
      (Or.inr ⟨x,t,hx,hξ,hA,Or.inl ⟨hm,rfl⟩⟩))
  intro v hv hm
  exact sub_le_comm.mp (le_csSup (global_bound hc hb r)
    (Or.inr ⟨x,t,hx,hξ,hA,Or.inr ⟨v,hv,hm,rfl⟩⟩))

theorem tends (one : FirstWindow.{w} α γ H C₂ c C)
    (two : SecondWindow.{w} α γ H C R B U)
    (hc : 0 < c) (hb : 0 < B) (hS : S.Finite) (hu : 0 < u)
    (M : ℝ) (r : ℕ → Regularization α) (hr : Vanishing r) :
    let e := fun n => sSup (errors.{w} α γ H C₂ c C R B U S u M (r n))
    (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) := by
  classical
  intro e
  have hn (n : ℕ) : 0 ≤ e n := le_csSup (global_bound hc hb (r n)) (Or.inl rfl)
  refine ⟨hn,tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun n => ha.trans_le (hn n)),?_⟩⟩
  intro b h
  have hp := half_pos h
  obtain ⟨δ,K,hδ,hK,g⟩ := (one _ hp).both (two hS.toFinset.toList _ hp)
  have hk := Real.rpow_pos_of_pos hu (powerIndex α γ)
  filter_upwards [hr.1.eventually (gt_mem_nhds (mul_pos hδ hk)),
    hr.2 (Icc (-(M+Real.sqrt u*K)) (M+Real.sqrt u*K)) isCompact_Icc.isBounded] with n a l
  refine lt_of_le_of_lt (csSup_le ⟨0,Or.inl rfl⟩ (error_bounds hp.le ?_)) (half_lt_self h)
  intro x t hx hξ hA
  have ht : G23.Sampling.Within δ K t.b.ξ t.b.A := by
    rw [hξ,hA]
    exact ⟨div_pos (r n).positive hk,(div_le_iff₀ hk).mpr a.le,zoom_contains hx l⟩
  exact ⟨(g t ht).1,fun v hv => (g t ht).2 v (by simpa using hv)⟩

end UniformVisit
end Unified.VisitPair
