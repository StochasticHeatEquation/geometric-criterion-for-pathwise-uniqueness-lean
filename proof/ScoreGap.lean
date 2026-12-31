import CausalStop

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Local16 (driver canonical_l1 cost_cover)
variable {b a : State I} {R : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ}
    {G : Measure Stable.Point → ℝ} {C : ℝ}

open Unified.Stable.Laplace Unified.BridgeScale
variable {w : Measure Stable.Point × Stable.Point → ℝ}

def diffField (M : Model I) (i : I) (s : ℝ≥0) (X Y : Ω → Unified.Theory11.Path I)
    (ω : Ω) (t : ℝ≥0) (y : ℝ) :=
  if s < t then siteRate M i X ω t y - siteRate M i Y ω t y else 0

open Classical in
def readGap (M : Model I) (α : Stable.Index) (i : I) (s : ℝ≥0) (a b : State I)
    (z : Measure Stable.Point × Stable.Point) :=
  if s < z.2.1 ∧ z.2 ∈ stripCell M i then
    M.e i * max (M.b (readLeft M α a (z.2.1,z.1) i) -
      M.b (readLeft M α b (z.2.1,z.1) i)) 0 / M.l * max z.2.2.2 0
  else 0

theorem readGap_causal (M : Model I) (α : Stable.Index) (i : I) (s : ℝ≥0) (a b : State I) :
    CausalRate (readGap M α i s a b) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨_,hl⟩ := M.lip
    have hm (x : State I) :
        Measurable (fun z : Measure Stable.Point × Stable.Point =>
          M.b (readLeft M α x (z.2.1,z.1) i)) :=
      hl.continuous.measurable.comp ((measurable_pi_apply i).comp
        ((readLeft_meas M α x).comp (measurable_snd.fst.prodMk measurable_fst)))
    have hi : MeasurableSet (stripCell M i) := measurable_snd.fst measurableSet_Ico
    unfold readGap
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurable_snd hi))
      (((measurable_const.mul (((hm a).sub (hm b)).max measurable_const)).div_const _).mul
        (measurable_snd.snd.snd.max measurable_const)) measurable_const
  · intro ν p
    unfold readGap
    split
    · exact mul_nonneg (div_nonneg (mul_nonneg (e_nonneg M i) (le_max_right ..)) M.hl.le)
        (le_max_right ..)
    · exact le_rfl
  · intro ν p q hq
    by_cases h : s < q.1
    · have ht : 0 < q.1 := lt_of_le_of_lt bot_le h
      simp only [readGap,readLeft_insert M α a ν p q.1 ht hq,
        readLeft_insert M α b ν p q.1 ht hq]
    · simp [readGap,h]

theorem gap_representation (hba : b ≤ a)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y) (i : I) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ p, driver (diffField M i s X Y) (ω,p) = readGap M α i s a b (N.N ω,p) := by
  filter_upwards [readLeft_eq hx,readLeft_eq hy,
    forever_order (isStoppingTime_const F 0) hy hx] with ω ex ey hxy p
  by_cases h : s < p.1
  · have ht : 0 < p.1 := lt_of_le_of_lt bot_le h
    have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    have he : pre (Y ω) p.1 ≤ pre (X ω) p.1 :=
      le_of_tendsto_of_tendsto (((hy p.1).paths ω).tendsto_nhdsLT_leftLim p.1)
        (((hx p.1).paths ω).tendsto_nhdsLT_leftLim p.1)
        (Eventually.of_forall fun u => (hxy hba u bot_le).1)
    have hb := sub_nonneg.mpr (M.mono (he i))
    simp only [driver,diffField,readGap,siteRate,h,ht,ite_true,true_and,
      stripCell,mem_setOf_eq,Unified.Theory11.amp,ex _ ht,ey _ ht,max_eq_left hb]
    split <;> ring
  · simp [driver,diffField,readGap,h]

theorem gap_compensated {U V : ℝ≥0 → Ω → ℝ} {i : I}
    (hu : Compensated N (whole M i X) U) (hv : Compensated N (whole M i Y) V)
    (s : ℝ≥0) :
    Compensated N (driver (diffField M i s X Y))
      (fun t ω => U t ω - V t ω - (U (min s t) ω - V (min s t) ω)) := by
  have hr := (hu.sub hv).after_stop (τ := fun _ => s) (isStoppingTime_const F s)
  have eq : driver (diffField M i s X Y) =
      (Stable.later (fun _ => s)).indicator (whole M i X - whole M i Y) := by
    rw [← siteRate_eq,← siteRate_eq]
    funext z
    by_cases h : s < z.2.1 <;> simp [driver,diffField,Stable.later,h,sub_mul]
  rw [eq]
  exact hr

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.readGap_causal
#print axioms Unified.Theory12.DC30.readGap_causal
#check Unified.Theory12.DC30.gap_representation
#print axioms Unified.Theory12.DC30.gap_representation
#check Unified.Theory12.DC30.gap_compensated
#print axioms Unified.Theory12.DC30.gap_compensated
