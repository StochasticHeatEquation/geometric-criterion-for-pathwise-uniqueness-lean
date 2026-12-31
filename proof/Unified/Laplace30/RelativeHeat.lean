import Unified.Laplace30.CappedHeat

/-! A direct relative short estimate under a verifiable heat condition
on the base. The condition is automatic when its mass is no larger than
the increment, and is weaker than this mass comparison. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}

theorem Test.relative_discard (hf : Test f L)
    (ip : ∀ μ, IsProbabilityMeasure (P μ)) (μ ν : State) :
    delta P f μ ν ≤ value P f μ * (1 - value P f (μ+ν)) := by
  let _ := ip μ
  unfold delta
  linarith [mul_le_of_le_one_left (value_nn P f (μ+ν)) (hf.value_le P μ)]

theorem relative_clipped (hs : SchemeTerminal.{u} r γ T P)
    (ok : RootAux.Admissible α γ) (ht : 0 < T) (hf : Test f L) (hb : 0 ≤ b)
    {δ : ℝ} (loss : ∀ ν, 1 - value P f ν ≤ b * mass ν + δ) (μ ν : State) :
    0 ≤ delta P f μ ν ∧
    delta P f μ ν ≤ min (∫ x, smooth T f x ∂ν.toMeasure)
      (value P f μ * min 1 (cappedHeat T b f μ + cappedHeat T b f ν + δ)) := by
  obtain ⟨h₀,h₁⟩ := hs.delta_heat ok ht hf μ ν
  refine ⟨h₀,le_min h₁ ((hf.relative_discard hs.prob μ ν).trans ?_)⟩
  refine mul_le_mul_of_nonneg_left (le_min (sub_le_self _ (value_nn _ _ _)) ?_)
    (value_nn _ _ _)
  rw [←hf.cap_add (NNReal.coe_pos.mpr ht) hb]
  exact clipped_loss hs ok ht hf hb loss _

def HardPair (P : Terminal) (T b : ℝ) (f : ℝ → ℝ) (μ ν : State) : Prop :=
  0 < mass ν ∧ 2*b*mass ν < 1 ∧
  b*mass ν < cappedHeat T b f μ ∧
  value P f μ * (2*b*mass ν) < ∫ x, smooth T f x ∂ν.toMeasure

theorem relative_hard (hs : SchemeTerminal.{u} r γ T P)
    (ok : RootAux.Admissible α γ) (ht : 0 < T) (hf : Test f L) (hb : 0 ≤ b)
    {δ : ℝ} (hd : 0 ≤ δ) (loss : ∀ ν, 1 - value P f ν ≤ b * mass ν + δ) (μ ν : State)
    (hp : HardPair P T b f μ ν → value P f μ * value P f ν ≤ value P f (μ+ν)) :
    0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ * (2*b*mass ν + δ) := by
  obtain ⟨h₀,h₁⟩ := relative_clipped hs ok ht hf hb loss μ ν
  refine ⟨h₀,?_⟩
  have hn := value_nn P f μ
  rcases (mass_nonneg ν).eq_or_lt with hz | hz
  · have heq : ν = 0 := by
      rw [mass_eq] at hz
      exact (FiniteMeasure.mass_zero_iff _).mp (NNReal.coe_eq_zero.mp hz.symm)
    rw [←hz,heq,delta,add_zero,sub_self,mul_zero,zero_add]
    exact mul_nonneg hn hd
  by_cases hbig : 1 ≤ 2*b*mass ν
  · exact (h₁.trans (min_le_right ..)).trans (mul_le_mul_of_nonneg_left
      ((min_le_left ..).trans (hbig.trans (le_add_of_nonneg_right hd))) hn)
  by_cases hbase : cappedHeat T b f μ ≤ b*mass ν
  · refine (h₁.trans (min_le_right ..)).trans (mul_le_mul_of_nonneg_left
      ((min_le_right ..).trans ?_) hn)
    linarith [hf.cap_le (NNReal.coe_pos.mpr ht) hb ν]
  by_cases hmean : (∫ x, smooth T f x ∂ν.toMeasure) ≤ value P f μ * (2*b*mass ν)
  · exact ((h₁.trans (min_le_left ..)).trans hmean).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) hn)
  have hprod := hp ⟨hz,lt_of_not_ge hbig,lt_of_not_ge hbase,lt_of_not_ge hmean⟩
  refine (sub_le_sub_left hprod (value P f μ)).trans ?_
  rw [←mul_one_sub]
  apply mul_le_mul_of_nonneg_left _ hn
  linarith [loss ν,mul_nonneg hb hz.le]

theorem short_without_product (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State, let b := C * (T:ℝ)^(-(powerIndex α γ + 1/2))
      0 ≤ delta P f μ ν ∧
      delta P f μ ν ≤ min (∫ x, smooth T f x ∂ν.toMeasure)
        (value P f μ * min 1 (cappedHeat T b f μ + cappedHeat T b f ν + ε)) ∧
      (¬HardPair P T b f μ ν → delta P f μ ν ≤ value P f μ * (2*b*mass ν + ε)) ∧
      (mass μ ≤ mass ν → delta P f μ ν ≤ value P f μ * (2*b*mass ν + ε)) := by
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  obtain ⟨C,hC,H⟩ := all_start_loss_B106.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht S L hS hdec ε he
  obtain ⟨ξ₀,R,hξ₀,hR,h⟩ := H T ht S L hS hdec ε he
  refine ⟨ξ₀,R,hξ₀,hR,?_⟩
  intro r hξ hD P hs f hf μ ν b
  have hC' := zero_lt_one.trans_le hC
  have hb : 0 ≤ b := by unfold b; positivity
  have cost := h r hξ hD P hs f hf
  have hfull := relative_clipped hs ok ht (hS f hf) hb cost μ ν
  have cheap (hno : ¬ HardPair P T b f μ ν) :=
    (relative_hard hs ok ht (hS f hf) hb he.le cost μ ν (fun hi => (hno hi).elim)).2
  refine ⟨hfull.1,hfull.2,cheap,?_⟩
  intro hμ
  exact cheap fun hi => (not_lt.mpr
    (((hS f hf).cap_le (NNReal.coe_pos.mpr ht) hb μ).trans
      (mul_le_mul_of_nonneg_left hμ hb))) hi.2.2.1

end Unified.Laplace30
