import Unified.Laplace30.GridLoss
import Unified.Laplace30.ShortKernel

/-! Comparison input for the short estimate alone. It is sufficient
to test a family with arbitrarily small relative error and to do so
only after exhausting the spatial cutoff and reducing xi. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


def VanishingGrid (α γ : ℝ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∀ L δ : ℝ, 0 < δ → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
    ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
    ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
    GridLoss P L ((T:ℝ)^(powerIndex α γ + 1/2)) δ

theorem vanishing_grid_of_atoms (hat : ∀ T : ℝ≥0, 0 < T → ∀ r : Regularization α,
    ∀ P : Terminal, SchemeTerminal.{u} r γ T P → ∀ L,
    AtomicProduct P L ((T:ℝ)^(powerIndex α γ + 1/2))) : VanishingGrid.{u} α γ := by
  intro T ht L δ hd
  exact ⟨1,1,zero_lt_one,zero_lt_one,fun r _ _ P hs => (hat T ht r P hs L).grid hd.le⟩

theorem vanishing_grid_of_mesh (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (mesh : Passage22.{u} ha hg) : VanishingGrid.{u} α γ := by
  apply vanishing_grid_of_atoms
  intro T ht r P hs L f hf _ _ n U V _ _ _ _ _ μ ν _ _ _ _
  obtain ⟨R,hw,hcut⟩ := mesh T ht r P hs
  exact (Mesh.actual_order ht hs.prob (hs.mean ht) hw hcut hf).2.1 μ ν

theorem short_grid_kernel {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,H⟩ := all_start_loss_B106.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht S L hS hd ε he
  obtain ⟨ξ₁,R₁,hξ₁,hR₁,h₁⟩ := H T ht S L hS hd _ (half_pos he)
  obtain ⟨ξ₂,R₂,hξ₂,hR₂,h₂⟩ := grid T ht L _ (half_pos he)
  refine ⟨min ξ₁ ξ₂,max R₁ R₂,lt_min hξ₁ hξ₂,hR₁.trans_le (le_max_left _ _),?_⟩
  intro r hξ hD P hs f hf μ ν
  have low := h₁ r (hξ.trans (min_le_left _ _))
    ((Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)).trans hD) P hs f hf ν
  have comp := h₂ r (hξ.trans (min_le_right _ _))
    ((Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)).trans hD) P hs
  refine ⟨(hs.delta_heat ⟨ha.1,ha.2,hg.1,hg.2⟩ ht (hS f hf) μ ν).1,?_⟩
  let a := powerIndex α γ + 1/2
  have hn := value_nn P f μ
  have hv := NNReal.coe_pos.mpr ht
  have hc := zero_lt_one.trans_le hC
  rcases (mass_nonneg ν).eq_or_lt with hz | hz
  · have heq : ν = 0 := by
      rw [mass_eq] at hz
      exact (FiniteMeasure.mass_zero_iff _).mp (NNReal.coe_eq_zero.mp hz.symm)
    rw [←hz,heq,delta,add_zero,sub_self,mul_zero,zero_add]
    exact mul_nonneg hn he.le
  by_cases hm : mass ν < (T:ℝ)^a
  · have hp := comp.borel hs ha hg ht (hS f hf) μ ν hz hm
    refine (sub_le_sub_left hp _).trans ?_
    rw [←mul_one_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hn
  · have hh : 1 ≤ (T:ℝ)^(-a) * mass ν := by
      rw [Real.rpow_neg hv.le,inv_mul_eq_div]
      exact (one_le_div (by positivity)).mpr (le_of_not_gt hm)
    have h' : 1 ≤ C * (T:ℝ)^(-a) * mass ν + ε := by
      rw [mul_assoc]
      exact (one_le_mul_of_one_le_of_one_le hC hh).trans (le_add_of_nonneg_right he.le)
    exact (sub_le_self _ (value_nn _ _ _)).trans (le_mul_of_one_le_right hn h')

theorem short_grid_cut {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ f ∈ S, ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (a b : Paths.Field Ω),
      SchemePath D r.scheme γ (μ+ν) X a → SchemePath D r.scheme γ μ Y b →
      let A := ∫ ω, payoff f (Y T ω) ∂Q
      let B := ∫ ω, payoff f (X T ω) ∂Q
      0 ≤ A-B ∧ A-B ≤ A * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,h⟩ := short_grid_kernel ha hg grid
  refine ⟨C,hC,?_⟩
  intro T ht S L hf hd ε he
  obtain ⟨ξ₀,R,hξ₀,hR,hh⟩ := h T ht S L hf hd ε he
  refine ⟨ξ₀,R,hξ₀,hR,?_⟩
  intro r hξ hD Ω m Q ip F iF jF D f hfs μ ν X Y a b hx hy
  obtain ⟨P,hs,law⟩ := terminal_family_B106 D r ⟨ha.1,ha.2,hg.1,hg.2⟩ T
  have hp : Measurable (payoff f) := (hf f hfs).obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted T).mono (F.le T) le_rfl
  have my := ((scheme_data hy).adapted T).mono (F.le T) le_rfl
  have e := hh r hξ hD P hs f hfs μ ν
  unfold delta value at e
  rw [law _ X a hx, law _ Y b hy, integral_map mx.aemeasurable hp.aestronglyMeasurable,
    integral_map my.aemeasurable hp.aestronglyMeasurable] at e
  exact e

end Unified.Laplace30
