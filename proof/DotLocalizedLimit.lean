import DotLocalizedUniform

/-! Full regularization filter on the original Fixed coefficients. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

/-- Simultaneous approach to zero and exhaustion of the line.
Membership asks for all intervals containing a given compact interval. -/
def smallAt {a : ℝ} (n : ℕ) (b : Fixed a) : Prop :=
  b.ξ ≤ 1/((n:ℝ)+1) ∧ Icc (-(n:ℝ)) (n:ℝ) ⊆ b.A

theorem smallAt_anti {a : ℝ} {n m : ℕ} (h : n ≤ m) {b : Fixed a}
    (hb : smallAt m b) : smallAt n b := by
  have hn : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
  exact ⟨hb.1.trans (one_div_le_one_div_of_le (by positivity) (by linarith)),
    (Icc_subset_Icc (neg_le_neg hn) hn).trans hb.2⟩

def regularLimit (a : ℝ) : Filter (Fixed a) where
  sets := {s | ∃ n : ℕ, ∀ b, smallAt n b → b ∈ s}
  univ_sets := ⟨0,fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨n,h⟩ hst
    exact ⟨n,fun b hb => hst (h b hb)⟩
  inter_sets := by
    rintro s t ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨max n m,fun b hb =>
      ⟨hn b (smallAt_anti (le_max_left _ _) hb),hm b (smallAt_anti (le_max_right _ _) hb)⟩⟩

theorem eventually_regular {a : ℝ} {p : Fixed a → Prop} :
    (∀ᶠ b in regularLimit a, p b) ↔ ∃ n : ℕ, ∀ b, smallAt n b → p b := Iff.rfl

theorem smallAt_exists (a : ℝ) (n : ℕ) : ∃ b : Fixed a, smallAt n b := by
  by_cases h : a = 2
  · let b : Fixed a := ⟨1/((n:ℝ)+1),by positivity,univ,inferInstance,
      fun ha => (ha.ne h).elim,fun _ => rfl⟩
    exact ⟨b,le_rfl,subset_univ _⟩
  · let b : Fixed a := ⟨1/((n:ℝ)+1),by positivity,Icc (-(n:ℝ)) (n:ℝ),
      inferInstance,fun _ => isCompact_Icc.isBounded,fun h' => (h h').elim⟩
    exact ⟨b,le_rfl,Subset.rfl⟩

instance regularLimit_neBot (a : ℝ) : (regularLimit a).NeBot := by
  refine ⟨fun h => ?_⟩
  have he : (∅ : Set (Fixed a)) ∈ regularLimit a := by rw [h]; simp
  obtain ⟨n,hn⟩ := he
  obtain ⟨b,hb⟩ := smallAt_exists a n
  exact hn b hb

theorem regular_small {a : ℝ} {η : ℝ} (hη : 0 < η) (R : ℝ) :
    ∀ᶠ b in regularLimit a, b.ξ ≤ η ∧ Icc (-R) R ⊆ b.A := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/η) R)
  have h1 := (le_max_left _ _).trans hn.le
  have h2 := (le_max_right _ _).trans hn.le
  apply eventually_regular.mpr
  refine ⟨n,fun b hb => ⟨hb.1.trans ?_,(Icc_subset_Icc (neg_le_neg h2) h2).trans hb.2⟩⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ hη).mp h1,hη]

end DotIntegrals.Localized
end
