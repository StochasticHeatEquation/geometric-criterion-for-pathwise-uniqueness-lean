import Unified.Laplace30.SeparateCells

/-! The comparison used on the genuine forward mesh needs only the
product at disjoint cell inputs. For each finite pair and test,
arbitrarily fine resolutions suffice. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Mesh
open Unified.Laplace30.Lattice

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


variable {M δ : ℝ} {R : ℕ → Profile → Measure Profile}

def priced (R : ℕ → Profile → Measure Profile) (hf : Test f L) (n : ℕ) :=
  forward (sites n) (width n) (test n hf).val (R n)

def SeparatedProduct (R : ℕ → Profile → Measure Profile) (L M δ : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ∀ hf : Test f L, Continuous f → HasCompactSupport f →
    ∀ μ ν : State, 0 < mass ν → mass ν < M →
    ∃ᶠ n in atTop, (∀ i ∈ sites n, starts n μ i = 0 ∨ starts n ν i = 0) →
      priced R hf n (starts n μ) * (priced R hf n (starts n ν) - δ) ≤
        priced R hf n (starts n μ + starts n ν)

theorem WeakPass.grid_loss (hw : WeakPass P R) (ip : ∀ μ, IsProbabilityMeasure (P μ))
    (hp : SeparatedProduct R L M δ) :
    GridLoss P L M δ := by
  intro f hf cf kf
  refine (Eventually.of_forall ?_).frequently
  intro j μ ν hm hn hz hM
  have sep := separated_starts (nodes_finite ..) (nodes_finite ..)
    (rounding_disjoint j _) hm hn
  have left := (tested hw ip hf cf μ).mul ((tested hw ip hf cf ν).sub_const δ)
  have right := tested hw ip hf cf (μ+ν)
  by_contra! bad
  have neg := (right.sub left).eventually (gt_mem_nhds (sub_neg.mpr bad))
  obtain ⟨n,hp',hs,hbad⟩ :=
    ((hp f hf cf kf μ ν hz hM).and_eventually (sep.and neg)).exists
  have hcomp := hp' fun i _ => hs i
  have hadd : starts n (μ+ν) = starts n μ + starts n ν := cells_add _ _ _ _
  rw [←hadd] at hcomp
  exact (not_lt.mpr (sub_nonneg.mpr hcomp)) hbad

theorem CutoffPass.separated (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ht : 0 < T) (hc : CutoffPass ha hg r T R) (hd : 0 ≤ δ) :
    SeparatedProduct R L M δ := by
  intro f hf cf kf μ ν hz hM
  refine (Eventually.of_forall ?_).frequently
  intro n _
  have h := lattice_dual_of_cutoff (width_pos n) r.positive ha.1 ha.2 hg.1 hg.2
    ht (activity r n) (binary r n) (test n hf) (R n) (hc n (test n hf))
  have nn : 0 ≤ priced R hf n (starts n μ) :=
    integral_nonneg (fun _ => (exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hd) nn).trans
    (h.2 _ (starts_mem n μ) _ (starts_mem n ν))

def SeparatedPass (α γ : ℝ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∀ L δ : ℝ, 0 < δ → ∃ ξ₀ A : ℝ, 0 < ξ₀ ∧ 0 < A ∧
    ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-A) A ⊆ r.D →
    ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
    ∃ R : ℕ → Profile → Measure Profile, WeakPass P R ∧
      SeparatedProduct R L ((T:ℝ)^(powerIndex α γ + 1/2)) δ

theorem SeparatedPass.grid (h : SeparatedPass.{u} α γ) : VanishingGrid.{u} α γ := by
  intro T ht L δ hd
  obtain ⟨ξ,A,hξ,hA,h'⟩ := h T ht L δ hd
  refine ⟨ξ,A,hξ,hA,?_⟩
  intro r h₁ h₂ P hs
  obtain ⟨R,hw,hp⟩ := h' r h₁ h₂ P hs
  exact hw.grid_loss hs.prob hp

theorem separated_of_mesh (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (h : Passage22.{u} ha hg) : SeparatedPass.{u} α γ := by
  intro T ht L δ hd
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro r _ _ P hs
  obtain ⟨R,hw,hc⟩ := h T ht r P hs
  exact ⟨R,hw,CutoffPass.separated ha hg ht hc hd.le⟩

end Unified.Laplace30.Mesh
