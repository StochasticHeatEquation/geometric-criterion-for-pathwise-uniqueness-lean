import Unified.Local16.HitOscillationL27Glue14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05

theorem L27_gridJ_eq (g : PaperGrid) (a : ℝ) :
    Unified.Hit27.gridJ g.q (g.Δ a) = g.J a := by
  unfold Unified.Hit27.gridJ PaperGrid.J samplingCount PaperGrid.Δ
  rw [samplingTau_eq,Unified.Hit27.lag]

theorem L27_sample_eq (g : PaperGrid) (a : ℝ) (i : Fin (g.J a)) :
    Unified.Hit27.sample g.q (g.Δ a) g.s1 (Fin.cast (L27_gridJ_eq g a).symm i) =
      g.v a i := by
  apply NNReal.eq
  unfold Unified.Hit27.sample PaperGrid.v sampleGrid
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [Fin.val_cast,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast]

theorem L27_terminal_eq (g : PaperGrid) :
    Unified.Hit27.endpoint g.q g.s1 = g.T := by
  apply NNReal.eq
  unfold Unified.Hit27.endpoint PaperGrid.T sampleTerminal
  rw [← paperGrid_tau_eq,Real.coe_toNNReal _ (by positivity)]
  push_cast
  rfl

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {α γ : ℝ}

/-- Exact physical finite grid transport of the *actual* L27 theorem.
The error and constants are unchanged, including all stopping-time slices. -/
theorem L27_paperGrid_tail (g : PaperGrid) (x R C C1 M err : ℝ)
    (h : ∀ {σ : Ω → WithTop ℝ≥0} (hs : IsStoppingTime F σ),
      Unified.Hit27.HitTail P X (Unified.Hit27.sample g.q (g.Δ (massPower α γ)) g.s1)
        (Unified.Hit27.endpoint g.q g.s1) hs x R g.q g.bStar
        (Unified.Local17.Physical.powerIndex α γ)
        (Unified.Local17.Physical.powerIndex α γ+1/2) C C1 M err) :
    ∀ {σ : Ω → WithTop ℝ≥0} (hs : IsStoppingTime F σ),
      Unified.Hit27.HitTail P X (g.v (massPower α γ)) g.T hs x R g.q g.bStar
        (k α γ) (massPower α γ) C C1 M err := by
  intro σ hs
  have ht := h hs
  unfold Unified.Hit27.HitTail at ht ⊢
  rw [L27_terminal_eq] at ht
  filter_upwards [ht] with w hw
  intro i
  have hi := hw (Fin.cast (L27_gridJ_eq g (massPower α γ)).symm i)
  rw [L27_sample_eq] at hi
  exact hi

/-- The exact original S-conditional ordinary hit estimate, derived from the
completed actual L27 same-driver theorem. The chosen error is independent
of the physical translation, centre, H, C1 and M. -/
theorem paperGrid_high_tail_sequence {Ωn : ℕ → Type*}
    [mn : ∀ n, MeasurableSpace (Ωn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ → FiniteMeasure ℝ}
    {Ln : ∀ n, ClockRoot.Driver (Pn n) (Fn n) α}
    {Bn : ℕ → Local16.Strong.Fixed α}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hex : HitLimit27.Exhausts Bn)
    (hX : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (ho : ∀ n, ∀ᵐ ω ∂Pn n, ∀ t, (Yn n t ω : Measure ℝ) ≤ (Xn n t ω : Measure ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : PaperGrid) (R : ℝ), 4 ≤ g.D0 → 7 ≤ |Real.log (g.q:ℝ)| →
      8 ≤ R → 0 ≤ g.bStar → ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ t : ℝ≥0, let gp : PaperGrid := {g with t:=t}
        ∀ x, |x| ≤ 2 → ∀ C1, 0 ≤ C1 → ∀ M : ℝ, ∀ H0 c0 C0 A : ℝ,
        let v := gp.v (massPower α γ)
        let H := gp.H α γ (Xn n) (Yn n) x R H0 c0 C0 C1 A
        ∀ i S, MeasurableSet[Fn n (v i)] S →
          S ⊆ first H i ∩ goodMass (Xn n) (Yn n) (v i) gp.η →
          Pn n (S ∩ (low (Xn n) gp.T (outerBall x R gp.q) (gp.η^2))ᶜ) ≤
          ENNReal.ofReal (Unified.Hit27.leading C C1*gp.η*(gp.τ:ℝ)^(-massPower α γ)+
            Unified.Hit27.remainder gp.bStar (M+1) (C1+1)*(gp.q:ℝ)^M+e n) * Pn n S := by
  obtain ⟨C,hC,Hall⟩ := Unified.Hit27.hit_exceedance_tail_actual ha hg
  obtain ⟨Q,hQ,hi,H⟩ := Hall (D:=Ln) (B:=Bn) hex hX
  refine ⟨C,hC,?_⟩
  intro g R hD0 hl hR hb
  have hq : 0 < g.q := samplingUnit_pos g.i hD0
  have hq1 : g.q ≤ 1 := samplingUnit_le_one g.i hD0
  have hΔ : 0 < (g.Δ (massPower α γ):ℝ) := samplingDelta_pos hq _ _
  obtain ⟨e,he,ht,ht',hseq⟩ := H g.q R g.bStar hq hq1 hl hR hb (g.Δ (massPower α γ)) hΔ
  refine ⟨fun n => e n/Unified.Hit27.gap,fun n => div_nonneg (he n) Unified.Hit27.gap_pos.le,ht',?_⟩
  filter_upwards [hseq] with n hn
  intro t gp x hx C1 hC1 M H0 c0 C0 A
  obtain ⟨_,_,hxData⟩ := original_inputs (hX n)

  exact paperGrid_tail_from_L27 gp x R H0 c0 C0 C1 A C M _ hxData.adapted (ho n)
    (zero_le_one.trans hC) hC1 (div_nonneg (he n) Unified.Hit27.gap_pos.le)
    (fun hs => L27_paperGrid_tail (P:=Pn n) (F:=Fn n) (X:=Xn n) (α:=α) (γ:=γ) gp x R C C1 M
      (e n/Unified.Hit27.gap) (fun hs => (hn x hx).2 C1 hC1 M gp.s1 hs) hs)

#print axioms L27_gridJ_eq
#print axioms L27_sample_eq
#print axioms L27_terminal_eq
#print axioms L27_paperGrid_tail
#print axioms paperGrid_high_tail_sequence
end SHEG14.FirstHit
