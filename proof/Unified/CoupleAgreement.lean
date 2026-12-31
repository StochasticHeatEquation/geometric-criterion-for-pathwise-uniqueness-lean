import Unified.CoupleUsual
import Unified.CoupleVariance

/-! Equality on a relative self-joining characterizes measurability given
the driver in L². A bounded injective transform handles unbounded inputs. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}


omit [IsProbabilityMeasure P] in
lemma zero_sq_iff {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, (f ω - g ω)^2 ∂P) = 0 ↔ f =ᵐ[P] g := by
  erw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) (hf.sub hg).integrable_sq]
  constructor
  · intro he
    filter_upwards [he] with ω h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  intro he
  filter_upwards [he] with ω h
  simp [h]

theorem Joining.agree_iff (j : Joining P N Q X Y) {f : Ω → ℝ}
    (hm : Measurable f) (hf : MemLp f 2 P) :
    f ∘ X =ᵐ[Q] f ∘ Y ↔ f =ᵐ[P] P[f|N] := by
  rw [← zero_sq_iff (hf.comp_measurePreserving j.left) (hf.comp_measurePreserving j.right),
    ← zero_sq_iff hf (hf.condExp one_le_two)]
  simp only [Function.comp_apply,variance_gap_L2 j.le j.left j.right j.rect hm hf]
  simp

lemma atan_L2 {f : Ω → ℝ} (hm : Measurable f) : MemLp (Real.arctan ∘ f) 2 P := by
  refine MemLp.of_bound (Real.continuous_arctan.measurable.comp hm).aestronglyMeasurable
    (Real.pi / 2) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩

theorem Joining.agree (j : Joining P N Q X Y) {f : Ω → ℝ} (hf : Measurable[N] f) :
    f ∘ Y =ᵐ[Q] f ∘ X := by
  have hm := Real.continuous_arctan.measurable.comp hf
  have hi := atan_L2 (P:=P) (hf.mono j.le le_rfl)
  have he := (j.agree_iff (hm.mono j.le le_rfl) hi).mpr
    (by rw [condExp_of_stronglyMeasurable j.le hm.stronglyMeasurable (hi.integrable one_le_two)])
  filter_upwards [he] with z h
  exact Real.arctan_injective h.symm

theorem Joining.agree_nat (j : Joining P N Q X Y) {f : Ω → ℕ} (hf : Measurable[N] f) :
    f ∘ Y =ᵐ[Q] f ∘ X := by
  have he := j.agree (show Measurable[N] (fun ω => (f ω : ℝ)) from (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hf)
  filter_upwards [he] with z h
  exact Nat.cast_injective (R:=ℝ) h

theorem Joining.causal (j : Joining P N Q X Y)
    (hh : H ≤ m) (hu : U ≤ m) (hi : Indep H U P) (hc : N ≤ (H ⊓ N) ⊔ U)
    {f : Ω → ℝ} (hm : Measurable[H] f) (hf : MemLp f 2 P) (he : f ∘ X =ᵐ[Q] f ∘ Y) :
    f =ᵐ[P] P[f|H ⊓ N] :=
  ((j.agree_iff (hm.mono hh le_rfl) hf).mp he).trans
    (past_condExp hh hu j.le hi hc (hf.integrable one_le_two) hm)

end Unified.Couple
