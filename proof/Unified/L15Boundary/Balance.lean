import DS5PositiveCut

/-! Only one ordinary mean identity on the cut is needed. Domination
from the nonnegative local test already supplies the other inequality. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SHEUnified.PairFive.Separate
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ} {J : ℕ}
    {p : Trial P F q H a K A h} {δ : Ω → State}
    {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ}

def Balance (p : Trial P F q H a K A h) : Prop :=
  (∫ w in p.cut, p.X 2 p.t w ∂P) = ∫ w in p.cut, p.mass 2 w ∂P

theorem endpoint_int (p : Trial P F q H a K A h) : Integrable (p.mass 2) P := by
  have h := DS5.Cut.int_mass p 2
  simpa only [DS5.Cut.killed,Function.comp_apply,DS5.Cut.last] using h

theorem value_int (p : Trial P F q H a K A h) : Integrable (p.X 2 p.t) P := by
  have last : (2:ℝ≥0) ∈ Icc p.t 2 := ⟨p.time,le_rfl⟩
  have ini : p.t ∈ Icc p.t (2:ℝ≥0) := ⟨le_rfl,p.time⟩
  have hi : Integrable (p.M p.t) P := p.mart.integrable ⟨p.t,ini⟩
  refine hi.mono' ((p.xm 2 last p.t ini).mono (F.le _) le_rfl).aestronglyMeasurable ?_
  filter_upwards [p.xn 2 last,p.bound 2 last p.t ini,p.dom p.t ini] with x hn hb hd
  rw [Real.norm_of_nonneg (hn _ ini)]
  exact hb.trans hd

theorem conditional_cap (p : Trial P F q H a K A h) :
    P[p.mass 2 | F p.t] ≤ᵐ[P] p.X 2 p.t := by
  have last : (2:ℝ≥0) ∈ Icc p.t 2 := ⟨p.time,le_rfl⟩
  have ini : p.t ∈ Icc p.t (2:ℝ≥0) := ⟨le_rfl,p.time⟩
  have loc := FarPair.condLocal le_rfl p.time (p.xm 2 last p.t ini) (p.loc 2 last) (p.xn 2 last)
  have hi := (endpoint_int p).congr (p.endpoint 2 last).symm
  have nn : 0 ≤ᵐ[P] p.X 2 2 := (p.xn 2 last).mono fun _ ok => ok 2 last
  filter_upwards [loc,condLExp_ofReal (F p.t) hi nn,
    condExp_congr_ae (m := F p.t) (p.endpoint 2 last),p.xn 2 last]
    with x hloc hreal same pos
  simp only [hreal,same] at hloc
  exact (ENNReal.ofReal_le_ofReal_iff (pos p.t ini)).mp hloc

theorem balance_iff (p : Trial P F q H a K A h) :
    Balance p ↔ P[p.mass 2 | F p.t] =ᵐ[P.restrict p.cut] p.X 2 p.t := by
  have ie := setIntegral_condExp (F.le p.t) (endpoint_int p) p.mc
  constructor
  · intro bal
    have hi : Integrable (p.X 2 p.t - P[p.mass 2 | F p.t]) (P.restrict p.cut) :=
      ((value_int p).sub integrable_condExp).integrableOn
    have pos : 0 ≤ᵐ[P.restrict p.cut] p.X 2 p.t - P[p.mass 2 | F p.t] := by
      filter_upwards [ae_restrict_of_ae (s := p.cut) (conditional_cap p)] with w le
      exact sub_nonneg.mpr le
    have eq : ∫ w in p.cut, (p.X 2 p.t - P[p.mass 2 | F p.t]) w ∂P = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub (value_int p).integrableOn integrable_condExp.integrableOn,ie,
        show (∫ w in p.cut, p.X 2 p.t w ∂P) = ∫ w in p.cut, p.mass 2 w ∂P from bal,sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae pos hi).mp eq] with w hw
    exact (sub_eq_zero.mp hw).symm
  · intro eq
    exact (integral_congr_ae eq.symm).trans ie

end SHEUnified.PairFive.Separate
