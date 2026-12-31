import L36Visits.Physical
import Unified.VisitPair.LinkVisits
import L36Grid

/- The two ordinary windows, literal observations, physical-unit
bounds and the requests for all fixed sampling grids share constants. -/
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

open G23.Sampling (Profile ChoiceData Within rate)
open Laplace30 (Regularization Vanishing)
open DotIntegrals.Localized (horizon)

namespace Paper

/-- This choice requires no first-visit parameter C₂. -/
theorem second_for_every_C (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H) :
    ∀ C : ℝ, 0 < C → ∃ R B U, 8 ≤ R ∧ 0 < B ∧ 0 < U ∧ SecondWindow.{w} α γ H C R B U := by
  intro C hC
  obtain ⟨L,hL,sh⟩ := short_physical.{w} ok
  obtain ⟨R,ε,B,hr,hε,hb,loc⟩ := L11.original_local_input.{w} ok hH C hC
  obtain ⟨K,hk,cut⟩ := second_constants hb (zero_le_one.trans hL)
  have ha : 0 ≤ powerIndex α γ + 1/2 := by
    have hn : 0 < 3-α := by linarith [ok.upper]
    have hd : 0 < α-α*γ := by nlinarith [ok.lower,ok.sub]
    unfold powerIndex
    positivity
  exact ⟨R,B/2,2*K+2*K/ε,hr,half_pos hb,by positivity,
    second_uniform ha (zero_le_one.trans hL) loc sh hr hε hk cut⟩

/-- Unit coordinates, also when the added mass is exactly zero. -/
def ordinary (α γ H C₂ c C R B U : ℝ) : Prop :=
  ∀ S : Set Slot, S.Finite → ∀ r : ℕ → Regularization α, Vanishing r →
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ (n : ℕ) (t : Trial.{w} α γ), t.b.ξ = (r n).ξ → t.b.A = (r n).D →
        result t H C₂ c C R B U S (e n)

theorem ordinary_of_uniform (win : uniform.{w} α γ H C₂ c C R B U) :
    ordinary.{w} α γ H C₂ c C R B U := by
  intro S hS r hr
  obtain ⟨e,he,hle,g⟩ := win S hS 1 zero_lt_one 0 r hr
  refine ⟨e,he,hle,?_⟩
  intro n t hξ hA
  refine g n 0 t (by simp) ?_ ?_
  · simpa only [Real.one_rpow,div_one] using hξ
  rw [hA]
  ext z
  simp [G23.Sampling.zoom]

def grids (one : FirstWindow.{w} α γ H C₂ c C) (two : SecondWindow.{w} α γ H C R B U) : Prop :=
  ∀ {s : ℕ → ℝ} (hs : ∀ p, 0 < s p) (slots : ℕ → List Slot) (extra : ℕ → List Profile.{j})
      {D : ℕ → Type i} (data : ChoiceData D),
    ∃ a : ∀ n, D n,
      (∀ n, Within (rate n) ((n:ℝ)+1) (data.ξ n (a n)) (data.active n (a n))) ∧
      ∀ p, ∃ e : ℕ → ℝ, GridBound (gridProfiles one two (hs p) (slots p) (extra p))
        (fun n => data.ξ n (a n)) (fun n => data.active n (a n))
        (fun n => data.mass n (a n)) e ∧
        Tendsto (fun n => weight (s p) (powerIndex α γ) * e n / data.mass n (a n)) atTop (𝓝 0)

theorem grids_of_visits (one : FirstWindow.{w} α γ H C₂ c C)
    (two : SecondWindow.{w} α γ H C R B U) : grids.{w,j,i} one two := by
  intro s hs slots extra D data
  obtain ⟨a,ha,g⟩ := select_grids one two hs slots extra data
  refine ⟨a,ha,?_⟩
  intro p
  obtain ⟨e,he⟩ := g p
  exact ⟨e,he,he.physical_rate⟩

end Paper

/-- Original two-visits-proof. The first and second visits are under the
ordinary law. SamplingUse consumes the very same first window under the
separate assumptions of biased-first-sampling-visit. -/
theorem two_visits_proof (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∀ᶠ H : ℝ in atTop, ∀ C₂ : ℝ, 0 < C₂ → ∃ c C, 0 < c ∧ 0 < C ∧
      ∃ one : FirstWindow.{w} α γ H C₂ c C, Link.SamplingUse.{w,j} one ∧
      ∃ R B U, 8 ≤ R ∧ 0 < B ∧ 0 < U ∧ ∃ two : SecondWindow.{w} α γ H C R B U,
        Paper.grids.{w,j,i} one two ∧ Paper.ordinary.{w} α γ H C₂ c C R B U ∧
        Paper.uniform.{w} α γ H C₂ c C R B U ∧
        ∀ S : Set Slot, S.Finite → ∀ u : ℝ, 0 < u → ∀ (M : ℝ) (r : ℕ → Regularization α),
          Vanishing r → ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
            ∀ n, Paper.bounds.{w} α γ H C₂ c C R B U S u M (r n) (e n) := by
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  filter_upwards [eventually_ge_atTop (horizon 1 γ)] with H hH
  have h₀ : 32 ≤ H := (le_max_left 32 _).trans hH
  have hpos : 0 < H := by linarith
  have second := Paper.second_for_every_C.{w} ok hH
  intro C₂ hC₂
  obtain ⟨c,C,hc,hC,one,_⟩ := visits_physical.{w} ok hH C₂ hC₂
  obtain ⟨R,B,U,hr,hb,hu,two⟩ := second C hC
  have win := Paper.uniform_of_visits one two hc hb
  exact ⟨c,C,hc,hC,one,Link.sampling_use h₀ hc hC one,R,B,U,hr,hb,hu,two,
    Paper.grids_of_visits one two,Paper.ordinary_of_uniform win,win,
    fun _ hS _ hs M r h => Paper.physical one two hc hb hpos hS hs M r h⟩

end Unified.VisitPair
