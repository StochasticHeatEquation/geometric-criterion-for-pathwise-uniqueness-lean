import Unified.Theory10.InsertHit
import Unified.Theory10.BandSource

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
namespace Inserts
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {i j : Fin n} {ω : Ω} {B : ℝ≥0}

variable {t : ℝ≥0}

theorem same_before (h : (I.time i ω) < I.hit B ω) :
    (I.limit B).mass i ω = I.mass i ω := by
  have htop : I.time i ω ≠ ⊤ := ne_top_of_lt h
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp htop
  exact I.unchanged hs.ge ((I.before_hit B s ω).mp (hs.trans_lt h)).le

theorem input_eq (G : Ω → ℝ × ℝ → ℝ)
    (flow : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (h : (p.1.toNNReal : WithTop ℝ≥0) ≤ I.hit B ω) :
    beforeInput (I.limit B) G flow ω p = beforeInput I G flow ω p := by
  unfold beforeInput
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (if I.time i ω < _ then flow (I.time i ω) _ p else _) = _
  by_cases hi : I.time i ω < (p.1.toNNReal : WithTop ℝ≥0)
  · rw [ite_eq_left hi,ite_eq_left hi,I.same_before (hi.trans_le h)]
  rw [ite_eq_right hi,ite_eq_right hi]

theorem read_eq (φ : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ) (h : I.used t ω ≤ B) :
    impulseRead t (I.limit B) φ ω = impulseRead t I φ ω := by
  apply Finset.sum_congr rfl
  intro i _
  change (if I.time i ω ≤ (t : WithTop ℝ≥0) then φ (I.time i ω) _ else _) = _
  by_cases hi : I.time i ω ≤ t
  · rw [ite_eq_left hi,ite_eq_left hi,I.unchanged hi h]
  rw [ite_eq_right hi,ite_eq_right hi]

theorem read_before (φ : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ)
    (h : (t : WithTop ℝ≥0) < I.hit B ω) :
    impulseRead t (I.limit B) φ ω = impulseRead t I φ ω :=
  I.read_eq φ ((I.before_hit B t ω).mp h).le

/-- At the crossing the prior terms are unchanged. Only the current batch
is read with its new masses. No terminal pairing at a random time is used. -/
theorem read_at (φ : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ)
    (h : (t : WithTop ℝ≥0) ≤ I.hit B ω) :
    impulseRead t (I.limit B) φ ω =
      (∑ i, if I.time i ω < (t : WithTop ℝ≥0) then φ (I.time i ω) (I.mass i ω) else 0) +
      ∑ i, if I.time i ω = (t : WithTop ℝ≥0) then φ t ((I.limit B).mass i ω) else 0 := by
  rw [impulse_split]
  refine congrArg (· + _) (Finset.sum_congr rfl ?_)
  intro i _
  change (if I.time i ω < (t : WithTop ℝ≥0) then φ (I.time i ω) _ else _) = _
  by_cases hi : I.time i ω < (t : WithTop ℝ≥0)
  · rw [ite_eq_left hi,ite_eq_left hi,I.same_before (hi.trans_le h)]
  rw [ite_eq_right hi,ite_eq_right hi]

theorem hit_mono {C : ℝ≥0} (h : B ≤ C) (ω : Ω) : I.hit B ω ≤ I.hit C ω := by
  by_contra! he
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt he)
  have ht := ((I.before_hit B s ω).mp (hs.trans_lt he)).trans_le h
  exact (I.before_hit C s ω).mpr ht |>.ne hs

theorem eventually_same (ω : Ω) :
    ∀ᶠ k : ℕ in atTop, (∀ i, (I.limit k).mass i ω = I.mass i ω) ∧ I.hit k ω = ⊤ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (I.used ⊤ ω)
  filter_upwards [eventually_ge_atTop k] with l hl
  have h : I.used ⊤ ω < l := hk.trans_le (by exact_mod_cast hl)
  refine ⟨fun i => I.unchanged le_top h.le,?_⟩
  by_contra he
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp he
  exact ((I.before_hit l s ω).mpr ((I.used_mono ω le_top).trans_lt h)).ne hs

theorem eventually_inputs (ω : Ω) :
    ∀ᶠ k : ℕ in atTop,
      (∀ G flow, beforeInput (I.limit k) G flow ω = beforeInput I G flow ω) ∧
      (∀ t φ, impulseRead t (I.limit k) φ ω = impulseRead t I φ ω) := by
  filter_upwards [I.eventually_same ω] with k hk
  refine ⟨fun G flow => funext fun p => I.input_eq G flow p (by rw [hk.2]; exact le_top),
    fun t φ => I.read_before φ ?_⟩
  rw [hk.2]
  exact WithTop.coe_lt_top _

end Inserts
end Unified.Theory10
