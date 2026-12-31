import Unified.DotTakeover.JointSamplingAncestorProjection14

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

universe w
def OrdinaryShortPoly (α γ : ℝ) (b : Fixed α) (J : Set ℝ) (ζ : ℝ)
    (T : ℝ≥0) (κ e : ℝ) : Prop :=
  ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α}
    (μ ν : FM) {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
    SchemePath d b.scheme γ μ Y v → SchemePath d b.scheme γ (μ+ν) X u →
    (∫ w, payoff J ζ (Y T w) ∂P) - (∫ w, payoff J ζ (X T w) ∂P) ≤
      (∫ w, payoff J ζ (Y T w) ∂P) * (κ*ν.toMeasure.real univ+e)

theorem ancestors_uniform_physical_poly {α γ C c : ℝ} (a : RootAux.Admissible α γ)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ L C₃ c₀ : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c₀ ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {M : ℝ}, 0 < M → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      (p : FM × FM), p.2.toMeasure = p.1.toMeasure + ENNReal.ofReal M • π₀ →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ p.2 X u → SchemePath d b.scheme γ p.1 Y v →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ,
      ∀ {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
        {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E}
        {f : Reader E} {record : Ω → E},
        RepresentsFamily sol ρ K f → ReaderHeat ρ f → ReaderInitial ρ f →
        (∀ s : ℝ≥0, Nonempty (ShiftKit ρ f s)) →
        MeasurePreserving record P ρ →
        (∀ᵐ w ∂P, ∀ t, readState f p.2 t (record w) = X t w) →
        (∀ᵐ w ∂P, ∀ t, readState f p.1 t (record w) = Y t w) →
      let k := powerIndex α γ
      let a₀ := k+1/2
      let ζ := terminalScale a₀ N
      c ≤ (readerF ρ f (Metric.ball y (r N)) ζ t p.1 -
        readerF ρ f (Metric.ball y (r N)) ζ t p.2)/M →
      ∀ err : ℕ → ℝ, (∀ n < N-2, 0 ≤ err n) →
      (∀ n < N-2, ShortInput ρ f (Metric.ball y (r N)) ζ
        (gridRem N t n) (C*(h (n+3))^(-a₀)) (err n)) →
      c₀*(N:ℝ) - (∑ i ∈ lateExact N, (2^(i-3):ℝ)*(err (i-3)/M))/C ≤
        ∑ i ∈ lateExact N, (h i)^(-a₀) * physicalAncestorObs P X Y t M y L k C₃ i := by
  classical
  let k := powerIndex α γ
  let a₀ := k+1/2
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀,k]; linarith [power_half_admissible a]
  obtain ⟨L,B,hL,hB,hbud⟩ := uniform_bad_budgets a₀ ha₀
  obtain ⟨C₃,K',hC₃,hK',hhigh⟩ := high_actual.{w} a hB
  refine ⟨L,C₃,c/(10*C),hL,hC₃,by positivity,?_⟩
  filter_upwards [hbud K' c hK' hc] with N hn
  intro Ω m P pr F cp rc d b M hM π₀ prπ p hp X Y u v hX hY t ht ht' y E mE sb ρ prρ sol K f record hf hh hz hkit hrecord hx hy k' a₀' ζ coarse err hErr hShort
  have ho : p.1.toMeasure ≤ p.2.toMeasure := by
    rw [hp]
    exact Measure.le_add_right le_rfl
  have hord := Strong.pathwise_order (d:=d) (b:=b) hY hX ho
  have hζ : 0 < ζ := terminalScale_pos _ _
  have ht₃ : h 3 < (t:ℝ) := by
    have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
    norm_num [Exterior.h] <;> linarith
  have hm := added_gap_mass p hM π₀ hp
  let init := Classical.choice (hkit (gridStart t))
  let kit := fun n => Classical.choice (hkit (gridDur N t n))
  have hH := (hhigh (d:=d) (b:=b) hM π₀ p hp hX hY t ht ht' y N (by omega : 3 ≤ N)
    hf.measurable hrecord hx hy).trans hn.2.2
  have hadX := (Unified.TerminalInterval.weak_data (d:=d) (b:=b.scheme) hX).adapted
  have hadY := (Unified.TerminalInterval.weak_data (d:=d) (b:=b.scheme) hY).adapted
  have H := ancestors_finite_exact hf hh hz p ho hn.1 ht₃ y k' C₃ hL hζ hM hC hc hm init kit
    coarse hn.2.1 hH err hErr hShort hX hY hadX hadY hrecord hx hy hord
  exact H.trans_eq (Finset.sum_congr rfl fun i _ => congrArg ((h i)^(-a₀') * ·)
    (ancestorObs_physical hf.measurable p t ht' hM y L k' C₃ i hX hY hadX hadY hrecord hx hy hord))


/-- These ordinary restarts are realized on the given arbitrary carrier
itself. The fixed standard-Borel record has universe 0; the physical
noise, filtration and probability space are genuinely universe w. -/
theorem white_short_reader_poly {Ω : Type w} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)
    {γ : ℝ} {b : Fixed 2} (a : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Laws WhiteData} [IsMarkovKernel K]
    {f : Reader WhiteData} (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    {J : Set ℝ} (hJ : MeasurableSet J) {ζ κ e : ℝ} {T : ℝ≥0}
    (hs : OrdinaryShortPoly.{w} 2 γ b J ζ T κ e) : ShortInput ρ f J ζ T κ e := by
  intro μ ν
  have y := realize_white W μ a hf
  have x := realize_white W (μ+ν) a hf
  have H := hs (d:=.white W) μ ν y x
  rw [white_readerF_actual y hf hJ ζ T,white_readerF_actual x hf hJ ζ T]
  exact H

theorem marked_short_reader_poly {Ω : Type w} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {δ : Stable.Index}
    (D : Stable.MarkedPRM δ P F)
    {γ : ℝ} {b : Fixed δ.val} (a : RootAux.Admissible δ.val γ)
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ] {K : Laws MarkedData} [IsMarkovKernel K]
    {f : Reader MarkedData} (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    {J : Set ℝ} (hJ : MeasurableSet J) {ζ κ e : ℝ} {T : ℝ≥0}
    (hs : OrdinaryShortPoly.{w} δ.val γ b J ζ T κ e) : ShortInput ρ f J ζ T κ e := by
  intro μ ν
  have y := realize_marked D μ a hf
  have x := realize_marked D (μ+ν) a hf
  have H := hs (d:=.marked D) μ ν y x
  rw [marked_readerF_actual y hf hJ ζ T,marked_readerF_actual x hf hJ ζ T]
  exact H

theorem ancestors_ordinary_poly {α γ C c : ℝ} (a : RootAux.Admissible α γ)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ L C₃ c₀ : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c₀ ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
      (∀ n < N-2, OrdinaryShortPoly.{w} α γ b (Metric.ball y (r N)) ζ
        (gridRem N t n) (C*(h (n+3))^(-a₀)) (err n)) →
      c₀*(N:ℝ) - (∑ i ∈ lateExact N, (2^(i-3):ℝ)*(err (i-3)/M))/C ≤
        ∑ i ∈ lateExact N, (h i)^(-a₀) * physicalAncestorObs P X Y t M y L k C₃ i := by
  classical
  obtain ⟨L,C₃,c₀,hL,hC₃,hc₀,H⟩ := ancestors_uniform_physical_poly.{w} a hC hc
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
      white_short_reader_poly W a hf measurableSet_ball (hShort n hn)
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
      marked_short_reader_poly D a hf measurableSet_ball (hShort n hn)
    exact hN (d:=.marked D) (b:=b) hM π₀ p hp hX hY t ht ht' y hf hh hz hkit mp hx hy hc' err hErr hs'

theorem ancestors_relative_sequence_poly {α γ C c : ℝ} (a : RootAux.Admissible α γ)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ L C₃ c₀ : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c₀ ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ ε : ℕ → ℕ → ℝ, (∀ n i, 0 ≤ ε n i) →
      (∀ i, i < N-2 → Tendsto (fun n => ε n i) atTop (𝓝 0)) →
      ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ n : ℕ,
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
        {M : ℝ}, 0 < M → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
        (p : FM × FM), p.2.toMeasure = p.1.toMeasure + ENNReal.ofReal M • π₀ →
        ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
        SchemePath d b.scheme γ p.2 X u → SchemePath d b.scheme γ p.1 Y v →
        ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y| ≤ 1 →
        let k := powerIndex α γ
        let a₀ := k+1/2
        let ζ := terminalScale a₀ N
        c ≤ ((∫ w, payoff (Metric.ball y (r N)) ζ (Y t w) ∂P) -
          (∫ w, payoff (Metric.ball y (r N)) ζ (X t w) ∂P))/M →
        ∀ err : ℕ → ℝ, (∀ i < N-2, 0 ≤ err i ∧ err i ≤ M*ε n i) →
        (∀ i < N-2, OrdinaryShortPoly.{w} α γ b (Metric.ball y (r N)) ζ
          (h (i+3)).toNNReal (C*(h (i+3))^(-a₀)) (err i)) →
        c₀*(N:ℝ) - E n ≤ ∑ i ∈ lateExact N, (h i)^(-a₀) * physicalAncestorObs P X Y t M y L k C₃ i := by
  classical
  obtain ⟨L,C₃,c₀,hL,hC₃,hc₀,H⟩ := ancestors_ordinary_poly.{w} a hC hc
  refine ⟨L,C₃,c₀,hL,hC₃,hc₀,?_⟩
  filter_upwards [H,eventually_ge_atTop (6:ℕ)] with N hN hn
  intro ε hε hlim
  have hlate (i : ℕ) (hi : i ∈ lateExact N) : i-3 < N-2 := by
    have hi' := Finset.mem_Icc.mp hi
    omega
  refine ⟨fun n => (∑ i ∈ lateExact N, (2^(i-3):ℝ)*ε n (i-3))/C,
    fun n => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hε _ _)) hC.le,
    relative_grid_error_zero_exact N C ε (fun i hi => hlim _ (hlate i hi)),?_⟩
  intro n Ω m P pr F cp rc d b M hM π₀ hpπ p hp X Y u v hX hY t ht ht' y hy k a₀ ζ hcoarse err hErr hShort
  have H' := hN (d:=d) (b:=b) hM π₀ p hp hX hY t ht ht' y hcoarse err
    (fun i hi => (hErr i hi).1) (fun i hi => by rw [gridRem_dyadic ht i hi]; exact hShort i hi)
  have e := relative_grid_error_le_exact hC hM err ε (n:=n) (N:=N) (fun i hi => (hErr _ (hlate i hi)).2)
  exact (sub_le_sub_left e _).trans H'

theorem coarse_ancestor_actual_poly {α γ H C₀ B : ℝ} (A : RootAux.Admissible α γ)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ b : Fixed α,
      b.ξ ≤ terminalScale (powerIndex α γ+1/2) N →
      Icc (-(coarseRadius α γ)) (coarseRadius α γ) ⊆ b.A →
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {d : ClockRoot.Driver P F α} (p : FM × FM) (π₀ : FM),
      (∫ x, heatKernel H x ∂p.1.toMeasure) ≤ C₀ →
      IsProbabilityMeasure π₀.toMeasure → Integrable (fun x : ℝ => x^2) π₀.toMeasure →
      (∫ x, x^2 ∂π₀.toMeasure) ≤ B →
      ∀ M : ℝ, 0 < M → M ≤ 1 → p.2 = p.1 + M.toNNReal • π₀ →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ p.2 X u → SchemePath d b.scheme γ p.1 Y v →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y|≤1 →
      let ζ := terminalScale (powerIndex α γ+1/2) N
      c ≤ ((∫ w, payoff (Metric.ball y (r N)) ζ (Y t w) ∂P) -
        (∫ w, payoff (Metric.ball y (r N)) ζ (X t w) ∂P))/M := by
  obtain ⟨c,hc,inc⟩ := Unified.AncestorPhysical30.raw_coarse.{w}
    ⟨A.lower,A.upper⟩ ⟨A.power,A.sub⟩ hH hC₀ hB
  refine ⟨c,hc,?_⟩
  intro N b hξ hD Ω m P pr F cp rc d p π₀ hp₁ hpπ hI hMom M hM hM' hp X Y u v hX hY t ht ht' y hy ζ
  have hg := terminal_test_geometry A N hy
  have hX' : SchemePath d b.scheme γ (p.1+M.toNNReal • π₀) X u := by rwa [← hp]
  have H := inc b t ht ht' Ω P F d p.1 π₀ hp₁ hpπ hI hMom
    (Metric.ball y (r N)) measurableSet_ball hg.2.1 ζ M hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
    hM hM' hξ hD X Y u v hX' hY
  rw [pathF_eq,pathF_eq] at H
  exact H

def PhysicalGridBoundPoly (α γ C : ℝ) (b : Fixed α) (N : ℕ) (I : Finset ℕ) (e : ℝ) : Prop :=
  ∀ i ∈ I, ∀ y : ℝ, |y| ≤ 1 →
    OrdinaryShortPoly.{w} α γ b (Metric.ball y (r N)) (terminalScale (powerIndex α γ+1/2) N)
      (h i).toNNReal (C*(h i)^(-(powerIndex α γ+1/2))) e

theorem ancestors_proof_of_C_poly {α γ H C₀ B C : ℝ} (A : RootAux.Admissible α γ)
    (hC : 1 ≤ C) (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ L C₃ c : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c ∧
    ∀ (b : ℕ → Fixed α) (m : ℕ → ℝ), (∀ n, 0 < m n) → (∀ n, m n ≤ 1) →
      Tendsto (fun n => (b n).ξ) atTop (𝓝 0) →
      (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Icc (-R) R ⊆ (b n).A) →
      (∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n / m n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, PhysicalGridBoundPoly.{w} α γ C (b n) N (Finset.Icc 3 N) (e n)) →
      ∀ᶠ N : ℕ in atTop,
      ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
          {d : ClockRoot.Driver P F α} (lo π₀ : FM),
        (∫ x, heatKernel H x ∂lo.toMeasure) ≤ C₀ →
        IsProbabilityMeasure π₀.toMeasure →
        Integrable (fun x : ℝ => x^2) π₀.toMeasure →
        (∫ x, x^2 ∂π₀.toMeasure) ≤ B →
        ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
        SchemePath d (b n).scheme γ (lo + (m n).toNNReal • π₀) X u →
        SchemePath d (b n).scheme γ lo Y v →
        ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y|≤1 →
        c*(N:ℝ)-E n ≤
          ∑ i ∈ lateExact N, (h i)^(-(powerIndex α γ+1/2)) *
            (let s := t-(h i).toNNReal
             ∫ w in {w | (∫ z, heatKernel (h i) (y-z) ∂(Y s w).toMeasure) ≤ C₃*(h i)^(powerIndex α γ)},
               (((gapState X Y s w : Measure ℝ) (Metric.ball y (L*r i))) /
                ((gapState X Y s w : Measure ℝ) univ)).toReal ∂Bias.law P (ratio X Y (m n)) 2) := by
  classical
  obtain ⟨c,hc,hcoarse⟩ := coarse_ancestor_actual_poly.{w} A hH hC₀ hB
  have hC' : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨L,C₃,c₀,hL,hC₃,hc₀,Hseq⟩ := ancestors_relative_sequence_poly.{w} A hC' hc
  refine ⟨L,C₃,c₀,hL,hC₃,hc₀,?_⟩
  intro b m hm hm' hξ hA hrelative
  filter_upwards [Hseq,eventually_ge_atTop (6:ℕ)] with N hn hN
  obtain ⟨e,helim,herate⟩ := hrelative N
  let ε : ℕ → ℕ → ℝ := fun n _ => |e n|/m n
  have εnn (n i : ℕ) : 0 ≤ ε n i := div_nonneg (abs_nonneg _) (hm n).le
  have εlim (i : ℕ) (_ : i < N-2) : Tendsto (fun n => ε n i) atTop (𝓝 0) := by
    have h := helim.abs
    simpa only [ε,abs_div,abs_of_pos (hm _),abs_zero] using h
  obtain ⟨E,hE,hElim,hAnc⟩ := hn ε εnn εlim
  refine ⟨E,hE,hElim,?_⟩
  let ζ := terminalScale (powerIndex α γ+1/2) N
  have hζ : 0 < ζ := terminalScale_pos _ _
  have hR : 0 < coarseRadius α γ := by unfold coarseRadius; positivity
  filter_upwards [herate,hξ.eventually_lt_const hζ,hA _ hR] with n he hreg hdom
  intro Ω ms P pr F cp rc d lo π₀ hlo hπ hI hMom X Y u v hX hY t ht ht' y hy
  letI := hπ
  let p : FM × FM := (lo,lo+(m n).toNNReal • π₀)
  have hp : p.2 = p.1 + (m n).toNNReal • π₀ := rfl
  have hinit := initial_measure_eq p (m n) π₀ hp
  have hc' := hcoarse N (b n) hreg.le hdom p π₀ hlo hπ hI hMom (m n) (hm n) (hm' n)
    hp hX hY t ht ht' y hy
  have hErr (j : ℕ) (_ : j < N-2) :
      0 ≤ |e n| ∧ |e n| ≤ m n * ε n j := by
    refine ⟨abs_nonneg _,?_⟩
    dsimp [ε]
    have h : |e n| = m n*(|e n|/m n) := by field_simp [(hm n).ne']
    exact h.le
  have hs (j : ℕ) (hj : j < N-2) :
      OrdinaryShortPoly.{w} α γ (b n) (Metric.ball y (r N)) ζ (h (j+3)).toNNReal
        (C*(h (j+3))^(-(powerIndex α γ+1/2))) |e n| := by
    have hj' : j+3 ∈ Finset.Icc 3 N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    intro Ω' ms' P' pr' F' cp' rc' d' μ ν X' Y' u' v' hY' hX'
    have hh := he (j+3) hj' y hy (d:=d') μ ν hY' hX'
    have hnonneg : 0 ≤ ∫ w, payoff (Metric.ball y (r N)) ζ (Y' (h (j+3)).toNNReal w) ∂P' :=
      integral_nonneg fun _ => Real.exp_nonneg _
    exact hh.trans (mul_le_mul_of_nonneg_left
      (show C*(h (j+3))^(-(powerIndex α γ+1/2))*ν.toMeasure.real univ+e n ≤
        C*(h (j+3))^(-(powerIndex α γ+1/2))*ν.toMeasure.real univ+|e n| by linarith [le_abs_self (e n)])
      hnonneg)
  have res := hAnc n (d:=d) (b:=b n) (hm n) π₀.toMeasure p hinit hX hY t ht ht' y hy hc'
    (fun _ => |e n|) hErr hs
  simp_rw [physicalAncestorObs_original] at res
  exact res

#print axioms ancestors_uniform_physical_poly
#print axioms white_short_reader_poly
#print axioms marked_short_reader_poly
#print axioms ancestors_ordinary_poly
#print axioms ancestors_relative_sequence_poly
#print axioms coarse_ancestor_actual_poly
#print axioms ancestors_proof_of_C_poly
end Unified.Local16.Ancestor14

namespace Unified.DotTakeover.JointSampling
open Unified.Local16.Ancestor14 Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
theorem selected_ancestor_grid_poly {α γ : ℝ} (A : RootAux.Admissible α γ)
    (p : ℕ → ManyLog.Pair.{w} α γ) (hSel : SelectedAncestorRate p) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ n, (p n).m ≤ 1) ∧
    ∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n/(p n).m) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, PhysicalGridBoundPoly.{w} α γ C (p n).coef N (Finset.Icc 3 N) (e n) := by
  obtain ⟨C,hC,e,he,he0,hed,hm,stage⟩ := hSel
  refine ⟨C,hC,hm,fun N => ⟨e,hed,?_⟩⟩
  filter_upwards [eventually_ge_atTop N] with n hN
  intro i hi y hy Ω ms P pr F cp rc d μ ν X Y u v hY hX
  have hi' := Finset.mem_Icc.mp hi
  let j := i-3
  have hj : j+3=i := by dsimp [j]; omega
  have hjn : j ≤ n := by dsimp [j]; omega
  have H := ((stage n).physical A N hN j hjn y hy hX hY).2
  rw [Unified.AncestorThreshold30.integralF_eq,Unified.AncestorThreshold30.integralF_eq,
    pathF_eq,pathF_eq,← Unified.Laplace30.ShortTransfer.power_eq] at H
  simpa only [Unified.AncestorThreshold30.J,Unified.AncestorThreshold30.η,
    Unified.AncestorThreshold30.duration,Unified.AncestorThreshold30.h,
    ← Unified.Laplace30.ShortTransfer.power_eq,Exterior.h,Exterior.r,terminalScale,hj] using H

theorem selected_same_pair_ancestors_poly {α γ : ℝ} (d : ManyLog.Data α γ)
    (p : ℕ → ManyLog.Pair.{w} α γ) (sample : ManyLog.Sampling d p ManyLog.cap)
    (hSel : SelectedAncestorRate p) :
    ∃ L C₃ c : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto E atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y| ≤ 1 →
      c*(N:ℝ)-E n ≤ ∑ i ∈ lateExact N, (h i)^(-(powerIndex α γ+1/2)) *
        (∫ w in {w | ManyLog.heat ((p n).Y ((t:ℝ)-h i).toNNReal w) (h i) y ≤ C₃*(h i)^(powerIndex α γ)},
          (p n).piBall ((t:ℝ)-h i) y (L*r i) w ∂(p n).Q) := by
  obtain ⟨C,hC,hm,hrate⟩ := selected_ancestor_grid_poly d.admissible p hSel
  obtain ⟨L,C₃,c,hL,hC₃,hc,H⟩ := ancestors_proof_of_C_poly.{w} (H:=64) (C₀:=d.C) (B:=d.C)
    d.admissible hC (by norm_num) d.C_pos.le d.C_pos.le
  refine ⟨L,C₃,c,hL,hC₃,hc,?_⟩
  have H' := H (fun n => (p n).coef) (fun n => (p n).m)
    (fun n => (p n).m_pos) hm sample.offset (fun R _ => sample.exhausts R) hrate
  filter_upwards [H'] with N hN
  obtain ⟨E,hE,hElim,hn⟩ := hN
  refine ⟨E,hE,hElim,?_⟩
  filter_upwards [hn] with n hn'
  intro t ht ht' y hy
  have hbox := pair_box_actual d.C_pos.le (sample.boxes n)
  have hX : SchemePath (p n).input (p n).coef.scheme γ
      ((p n).base+(p n).m.toNNReal • (p n).π₀) (p n).X (p n).x := by
    rw [← (p n).inc_eq]; exact (p n).upper
  have H := hn' (d:=(p n).input) (p n).base (p n).π₀ hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
    hX (p n).lower t ht ht' y hy
  apply H.trans_eq
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  rw [← physicalAncestorObs_original,selected_cut_original d.admissible (p n) t ht]

#print axioms selected_ancestor_grid_poly
#print axioms selected_same_pair_ancestors_poly
end Unified.DotTakeover.JointSampling
