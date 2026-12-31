import STV8DriverLaw

/-! The concrete truncated Poisson integrals see no points at or before
the edit time. The compensation term is unchanged. The transfer to the
outer-probability limit does not use a measurable supremum version. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}

def later (t : ℝ≥0) : Set Point := {p | t < p.1}

theorem clip_zero (n : ℕ) : clipMark n 0 = 0 := by
  simp [clipMark]

theorem primitive_later {μ ν : Measure Point}
    (same : μ.restrict (later t) = ν.restrict (later t))
    (f : Point → ℝ) (early : ∀ p : Point, p.1 ≤ t → f p = 0) (n : ℕ) (r : ℝ≥0) :
    primitive j μ f n r = primitive j ν f n r := by
  have ml : MeasurableSet (later t) := measurableSet_lt measurable_const measurable_fst
  let B := (exhaustion j n).carrier ∩ {p : Point | p.1 ≤ r}
  have cutAt (M : Measure Point) :
      ∫ p in B, clipMark n (f p) ∂M =
      ∫ p in B, clipMark n (f p) ∂(M.restrict (later t)) := by
    have h : ∀ p ∉ later t, clipMark n (f p) = 0 := by
      intro p hp
      rw [early p (le_of_not_gt hp),clip_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=M.restrict B) h,
      Measure.restrict_restrict ml,Measure.restrict_restrict' ml,inter_comm]
  unfold primitive
  rw [cutAt μ,cutAt ν,same]

theorem primitive_zero (j : Stable.Index) (μ : Measure Point) (n : ℕ) (r : ℝ≥0) :
    primitive j μ (fun _ => 0) n r = 0 := by
  simp [primitive,clip_zero]

def pullPoint (D : Set Ω) (η : Ω → Ω) (L : Ω → Point → ℝ) :=
  fun w => D.indicator (fun z => L (η z)) w

theorem Chart.integral (c : Chart P F t S D θ η)
    (same : ∀ w, (V.N w).restrict (later t) = (V.N (η w)).restrict (later t))
    (early : ∀ w (p : Point), p.1 ≤ t → L w p = 0)
    (hi : IsIntegral V L I) :
    IsIntegral V (pullPoint D η L) (pullMass D η I) := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hi T ε hε) (fun n => bot_le) ?_
  intro n
  refine le_trans (measure_mono ?_) (c.outer _)
  rintro w ⟨r,hr,bad⟩
  by_cases hw : w ∈ D
  · rw [pullPoint,indicator_of_mem hw,pullMass,indicator_of_mem hw,
      primitive_later (same w) _ (early (η w))] at bad
    exact ⟨⟨r,hr,bad⟩,hw⟩
  · rw [pullPoint,indicator_of_notMem hw,pullMass,indicator_of_notMem hw] at bad
    change ε < |primitive j (V.N w) (fun _ => 0) n r - 0| at bad
    rw [primitive_zero,sub_zero,abs_zero] at bad
    exact False.elim (hε.not_ge bad.le)

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Chart.integral
