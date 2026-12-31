import Unified.Laplace30.HitOriginalDirect
import Unified.DotTakeover.JointSamplingReaders

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.JointSampling
open Unified.ManyLog (Data Pair Sampling)
open Unified.DotTakeover.SampleUpper (ordinaryRealizedKernel ordinary_realized_kernel)
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open Unified.Laplace30 Unified.Local16.Window05
open SHEG14.FirstHit
universe w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

/-- Any two actually realized ordinary terminal kernels on the same
    physical driver and coefficient are equal for every duration and start. -/
theorem realized_same_kernel {α γ : ℝ} {Ω : Type w} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {D : ClockRoot.Driver P F α}
    {B : Strong.Fixed α} {K L : ℝ≥0 → Terminal}
    (hK : Hit27.Realized D B γ K) (hL : Hit27.Realized D B γ L) : K = L := by
  funext t μ
  obtain ⟨X,x,hX,hXK⟩ := hK μ
  obtain ⟨Y,y,hY,hYL⟩ := hL μ
  rw [← hXK t, ← hYL t]
  apply Measure.map_congr
  filter_upwards [Strong.pathwise_unique (b:=B) hX hY] with ω hω
  exact hω.1 t

/-- The original hit-oscillation inequality on the exact already selected
    physical p. The normalized observation, first hit, weights, likelihood
    and endpoint are not replaced by laws or by another diagonal. -/
def SamePairHitOscillation {α γ : ℝ} (p : ℕ → Pair.{w} α γ)
    (D0 : ℝ≥0) (b R : ℝ) : Prop :=
  ∃ Cshort C : ℝ, 1 ≤ Cshort ∧ 1 ≤ C ∧
    ∀ i : ℕ, let g := PaperGrid.mk 0 i D0 b
      7 ≤ |Real.log (g.q:ℝ)| → 0 < g.J (massPower α γ) →
      ∀ C1 : ℝ, 0 ≤ C1 →
      let Ctail := Hit27.leading C C1
      ∀ M : ℝ, 0 < M →
      let CM := Hit27.remainder b (M+1) (C1+1)
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ t : ℝ≥0, 5/4 ≤ t → t ≤ 3/2 → ∀ x : ℝ, |x| ≤ 2 →
        let gp : PaperGrid := {g with t:=t}
        ∀ H0 c0 C0 A : ℝ, 4*(Real.exp 1*Cshort+2*Ctail) ≤ A →
        let H := gp.H α γ (p n).X (p n).Y x R H0 c0 C0 C1 A
        (∫⁻ ω, hitWeight H (sampleW (p n).X (p n).Y (gp.v (massPower α γ)) x R gp.q) ω ∂(p n).Q) ≤
          4*(∫⁻ ω in oscLog (p n).D (gp.s1+gp.q) gp.T,
              normalized (p n).X (p n).Y gp.T (testOne (outerBall x R gp.q)) ω ∂(p n).Q) +
            ENNReal.ofReal (8*CM*(gp.q:ℝ)^M+ε n)

/-- Consume the actual B106 selected_short_readers on the original p.
    Its common outer errors were forced before physical selection, and
    the R19 existential ordinary kernel is proved equal to that reader. -/
theorem selected_same_pair_hit_oscillation {α γ : ℝ}
    (d : Data α γ) (p : ℕ → Pair.{w} α γ) {Kcap : ℕ → ℝ}
    (sample : Sampling d p Kcap) (D0 : ℝ≥0) (hD0 : 4 ≤ D0)
    (b R : ℝ) (hb : 0 < b) (hR : 8 ≤ R)
    (short : SelectedShortRate d.admissible p D0 b R) :
    SamePairHitOscillation p D0 b R := by
  have ok := d.admissible
  obtain ⟨Cs,hCs,e,he,he0,hed,inner,outer⟩ :=
    selected_short_readers ok p D0 short
  obtain ⟨C,hC,H⟩ := hit_oscillation_original_direct.{w}
    ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ Cs (zero_le_one.trans hCs)
  have hex : HitLimit27.Exhausts (fun n => (p n).coef) :=
    ⟨sample.offset,fun R _ => sample.exhausts R⟩
  have hstart : ∀ n, (p n).base.toMeasure ≤ ((p n).base+(p n).inc).toMeasure := by
    intro n
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  letI : ∀ n, IsProbabilityMeasure (p n).P := fun n => (p n).prob
  letI : ∀ n, (p n).F.IsComplete (p n).P := fun n => (p n).complete
  letI : ∀ n, (p n).F.IsRightContinuous := fun n => (p n).rc
  obtain ⟨K,hK,H'⟩ := H (Ωn:=fun n => (p n).Ω) (mn:=fun n => (p n).space)
    (Fn:=fun n => (p n).F) (Pn:=fun n => (p n).P)
    (Xn:=fun n => (p n).X) (Yn:=fun n => (p n).Y)
    (un:=fun n => (p n).x) (wn:=fun n => (p n).y)
    (μn:=fun n => (p n).base+(p n).inc) (νn:=fun n => (p n).base)
    (Ln:=fun n => (p n).input) (Bn:=fun n => (p n).coef)
    (dn:=fun n => (p n).m) (kn:=Kcap) hex
    (fun n => (p n).upper) (fun n => (p n).lower) hstart
    (fun n => (p n).m_pos) (fun n => (p n).initial_mass)
    sample.mass sample.diverges sample.low
  have hKsame : ∀ n, K n = ordinaryRealizedKernel ok (p n).input (p n).coef :=
    fun n => realized_same_kernel (hK n) (ordinary_realized_kernel ok (p n).input (p n).coef)
  refine ⟨Cs,C,hCs,hC,?_⟩
  intro i g hl hJ C1 hC1 Ctail M hM CM
  have hshort : ∀ᶠ n in atTop, ∀ t : ℝ≥0, 5/4 ≤ t → t ≤ 3/2 →
      ∀ x : ℝ, |x| ≤ 2 → let gp : PaperGrid := {g with t:=t}
      ∀ j : Fin (gp.J (massPower α γ)),
        Hit27.ShortError (K n (gp.T-gp.v (massPower α γ) j))
          (Hit27.test x R gp.q gp.bStar)
          ((gp.T-gp.v (massPower α γ) j:ℝ≥0):ℝ) (massPower α γ) Cs (e n) := by
    filter_upwards [outer i] with n hn
    intro t ht ht' x hx gp j
    rw [hKsame n]
    exact (hn t x hx j).shortError
  exact H' g R hD0 hl hR hb hJ e he hed hshort C1 hC1 M hM

/-- Preserve arbitrary already-selected first/ancestor/occupation inputs A.
    In particular take A to be the L01 master selector's entire remaining
    conjunction, with no fresh physical sequence. -/
theorem augment_selected_hit_oscillation {α γ : ℝ}
    (d : Data α γ) (D0 : ℝ≥0) (hD0 : 4 ≤ D0) (b R : ℝ)
    (hb : 0 < b) (hR : 8 ≤ R) {Kcap : ℕ → ℝ}
    (A : (ℕ → Pair.{w} α γ) → Prop)
    (selected : ∃ p : ℕ → Pair.{w} α γ,
      Sampling d p Kcap ∧ A p ∧ SelectedShortRate d.admissible p D0 b R) :
    ∃ p : ℕ → Pair.{w} α γ, Sampling d p Kcap ∧ A p ∧
      SelectedShortRate d.admissible p D0 b R ∧ SamePairHitOscillation p D0 b R := by
  obtain ⟨p,hp,hA,hs⟩ := selected
  exact ⟨p,hp,hA,hs,selected_same_pair_hit_oscillation d p hp D0 hD0 b R hb hR hs⟩

#print axioms realized_same_kernel
#print axioms selected_same_pair_hit_oscillation
#print axioms augment_selected_hit_oscillation
end Unified.DotTakeover.JointSampling