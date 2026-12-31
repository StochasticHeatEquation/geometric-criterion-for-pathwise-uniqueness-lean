import Unified.Local16.AncestorUniform14
import Unified.Local16.StrongEveryActual

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.Group22.PathReader (leftDensity)

/-- The named original short estimate phrased only in terms of ordinary
physical terminal laws of two actual regularized paths, same driver.
No choice of canonical reader enters this interface. -/
def OrdinaryShort (α γ : ℝ) (b : Fixed α) (J : Set ℝ) (ζ : ℝ)
    (T : ℝ≥0) (κ e : ℝ) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α}
    (μ ν : FM) {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
    SchemePath d b.scheme γ μ Y v → SchemePath d b.scheme γ (μ+ν) X u →
    (∫ w, payoff J ζ (Y T w) ∂P) - (∫ w, payoff J ζ (X T w) ∂P) ≤
      (∫ w, payoff J ζ (Y T w) ∂P) * (κ*ν.toMeasure.real univ+e)

theorem white_short_reader {γ : ℝ} {b : Fixed 2} (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Laws WhiteData} [IsMarkovKernel K]
    {f : Reader WhiteData} (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    {J : Set ℝ} (hJ : MeasurableSet J) {ζ κ e : ℝ} {T : ℝ≥0}
    (hs : OrdinaryShort 2 γ b J ζ T κ e) : ShortInput ρ f J ζ T κ e := by
  intro μ ν
  obtain ⟨S,hcore,W,Y,v,y⟩ := white_source b h μ
  have x := realize_white W (μ+ν) h hf
  have H := hs (d:=.white W) μ ν y x
  rw [white_readerF_actual y hf hJ ζ T,white_readerF_actual x hf hJ ζ T]
  exact H

theorem marked_short_reader {γ : ℝ} {δ : Stable.Index} {b : Fixed δ.val}
    (h : RootAux.Admissible δ.val γ)
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ] {K : Laws MarkedData} [IsMarkovKernel K]
    {f : Reader MarkedData} (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    {J : Set ℝ} (hJ : MeasurableSet J) {ζ κ e : ℝ} {T : ℝ≥0}
    (hs : OrdinaryShort δ.val γ b J ζ T κ e) : ShortInput ρ f J ζ T κ e := by
  intro μ ν
  obtain ⟨S,hcore,D,Y,v,y⟩ := marked_source δ b h μ
  have x := realize_marked D (μ+ν) h hf
  have H := hs (d:=.marked D) μ ν y x
  rw [marked_readerF_actual y hf hJ ζ T,marked_readerF_actual x hf hJ ζ T]
  exact H

/-- Unified physical ancestor inequality. The common reader, both
branches' actual joint laws, measurable restart, all-level independent
future and order are internally supplied, not extra premises. The two
remaining named analytic inputs here are the original coarse lower
bound and the original ordinary short relative error. -/
theorem ancestors_ordinary {α γ C c : ℝ} (a : RootAux.Admissible α γ)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ L C₃ c₀ : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c₀ ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {M : ℝ}, 0 < M → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      (p : FM × FM), p.2.toMeasure = p.1.toMeasure + ENNReal.ofReal M • π₀ →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ p.2 X u → SchemePath d b.scheme γ p.1 Y v →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ,
      let k := powerIndex α γ
      let a₀ := k+1/2
      let ζ := terminalScale a₀ N
      c ≤ ((∫ w, payoff (Metric.ball y (r N)) ζ (Y t w) ∂P) -
        (∫ w, payoff (Metric.ball y (r N)) ζ (X t w) ∂P))/M →
      ∀ err : ℕ → ℝ, (∀ n < N-2, 0 ≤ err n) →
      (∀ n < N-2, OrdinaryShort α γ b (Metric.ball y (r N)) ζ
        (gridRem N t n) (C*(h (n+3))^(-a₀)) (err n)) →
      c₀*(N:ℝ) - (∑ i ∈ late N, (2^(i-3):ℝ)*(err (i-3)/M))/C ≤
        ∑ i ∈ late N, (h i)^(-a₀) * physicalAncestorObs P X Y t M y L k C₃ i := by
  classical
  obtain ⟨L,C₃,c₀,hL,hC₃,hc₀,H⟩ := ancestors_uniform_physical a hC hc
  refine ⟨L,C₃,c₀,hL,hC₃,hc₀,?_⟩
  filter_upwards [H] with N hN
  intro Ω m P pr F cp rc d b M hM π₀ hpπ p hp X Y u v hX hY t ht ht' y k a₀ ζ hcoarse err hErr hShort
  cases d with
  | white W =>
    obtain ⟨ρ,hρ,K,hK,f,hf,hr,ha⟩ := white_on_every_input.{0} b a
    letI := hρ
    letI := hK
    obtain ⟨mp,hx⟩ := white_original (b:=b) hX hf
    obtain ⟨_,hy⟩ := white_original (b:=b) hY hf
    have hh := white_reader_heat a hf
    have hz := white_reader_initial a hf
    have hkit (s : ℝ≥0) : Nonempty (ShiftKit ρ f s) := by
      obtain ⟨kit,_⟩ := white_shift_kit a hf hr s
      exact ⟨kit⟩
    have hc' : c ≤ (readerF ρ f (Metric.ball y (r N)) ζ t p.1 -
        readerF ρ f (Metric.ball y (r N)) ζ t p.2)/M := by
      rw [white_readerF_actual hY hf measurableSet_ball ζ t,
        white_readerF_actual hX hf measurableSet_ball ζ t]
      exact hcoarse
    have hs' (n : ℕ) (hn : n < N-2) : ShortInput ρ f (Metric.ball y (r N)) ζ
        (gridRem N t n) (C*(h (n+3))^(-a₀)) (err n) :=
      white_short_reader a hf measurableSet_ball (hShort n hn)
    exact hN (d:=.white W) (b:=b) hM π₀ p hp hX hY t ht ht' y hf hh hz hkit mp hx hy hc' err hErr hs'
  | marked D =>
    obtain ⟨ρ,hρ,K,hK,f,hf,hr,ha⟩ := marked_on_every_input.{0} _ b a
    letI := hρ
    letI := hK
    obtain ⟨mp,hx⟩ := marked_original_map (b:=b) hX hf
    obtain ⟨_,hy⟩ := marked_original_map (b:=b) hY hf
    have hh := marked_reader_heat _ a hf
    have hz := marked_reader_initial _ a hf
    have hkit (s : ℝ≥0) : Nonempty (ShiftKit ρ f s) := by
      obtain ⟨kit,_⟩ := marked_shift_kit _ a hf hr s
      exact ⟨kit⟩
    have hc' : c ≤ (readerF ρ f (Metric.ball y (r N)) ζ t p.1 -
        readerF ρ f (Metric.ball y (r N)) ζ t p.2)/M := by
      rw [marked_readerF_actual hY hf measurableSet_ball ζ t,
        marked_readerF_actual hX hf measurableSet_ball ζ t]
      exact hcoarse
    have hs' (n : ℕ) (hn : n < N-2) : ShortInput ρ f (Metric.ball y (r N)) ζ
        (gridRem N t n) (C*(h (n+3))^(-a₀)) (err n) :=
      marked_short_reader a hf measurableSet_ball (hShort n hn)
    exact hN (d:=.marked D) (b:=b) hM π₀ p hp hX hY t ht ht' y hf hh hz hkit mp hx hy hc' err hErr hs'

#print axioms white_short_reader
#print axioms marked_short_reader
#print axioms ancestors_ordinary
end Unified.Local16.Ancestor14
