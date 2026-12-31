import Unified.AbsorbedSpectral.Family

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
open Unified.Local19
open SHEUnified.K3
open Theory06.Vague (density code tests)
universe v
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic

variable {i : Option Stable.Index} {γ : ℝ} {r : ℝ≥0} {f : AbsorptionSign.Test}
  (sf : HasCompactSupport (⇑f)) (hf : ∀ x, 0 ≤ f x)
variable {p : ℕ → Ready.{v} i γ r} {x : ∀ n, (p n).w.Ω → Slice}
variable {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}
variable {δ : ℕ → ℝ≥0} (hd : ∀ n, 0 < δ n)

theorem small_real (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ τ : ℝ, τ ∈ Ioo (0:ℝ) 1 ∧ ENNReal.ofReal τ < ε := by
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hε zero_lt_one)
  have h1 := hu.trans_le (min_le_right ε 1)
  have h2 := hu.trans_le (min_le_left ε 1)
  have hf : t ≠ ∞ := ne_top_of_lt h1
  refine ⟨t.toReal,⟨ENNReal.toReal_pos ht.ne' hf,?_⟩,?_⟩
  · exact (ENNReal.toReal_strict_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
  · rwa [ENNReal.ofReal_toReal hf]


theorem CutRecord.test_integral {p : Ready.{v} i γ r} {x : p.w.Ω → Slice}
    {Q : ProbabilityMeasure Slice} (rec : CutRecord p x Q) (hf : ∀ x, 0 ≤ f x) (hg : γ < 1)
    (j : Fin 2) (ψ : ↥tests) :
    ∀ᵐ a ∂p.w.P, (∫ y, ψ.val y * Theory06.Vague.transform γ f (p.g j a) y) =
      transformedCode γ f (profileOf (x a) j) ψ := by
  filter_upwards [rec.read j,p.ag j] with a h r
  let q := profileOf (x a) j
  have eq := density_eq_ae r.1.aestronglyMeasurable.aemeasurable
    (read_pos q).1.aestronglyMeasurable.aemeasurable r.2.1 (read_pos q).2
    (r.2.2.symm.trans h.1.symm)
  have hpos := Theory06.Vague.transform_loc hg f.continuous hf (read_pos q)
  rw [transformedCode,Theory06.Vague.code,Theory06.Vague.density_test hpos]
  apply integral_congr_ae
  filter_upwards [eq] with y hy
  rw [show Theory06.Vague.transform γ f (p.g j a) y =
    Theory06.Vague.transform γ f (JointTransport.Rigidity.read q) y by unfold Theory06.Vague.transform; rw [hy],mul_comm]

def sequenceLaw (n : ℕ) : Measure (p n).w.Ω :=
  (p n).law sf hf (δ n) (hd n)

theorem family_test_small (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (rec : ∀ n, CutRecord (p n) (x n) (Q n)) (lim : Tendsto Q atTop (𝓝 R))
    (hδ : Tendsto (fun n => (δ n:ℝ)) atTop (𝓝[>] (0:ℝ)))
    (ψ : ↥tests) (j : Fin 2) (ε : ℝ) (he : 0 < ε) :
    vanishes (sequenceLaw sf hf (p:=p) hd)
      (fun n => {w | ε < |code ((p n).terminal (δ n) j w : Measure ℝ) ψ -
        transformedCode γ f (profileOf (x n w) j) ψ|}) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro e he'
  obtain ⟨τ,hτ,hτ'⟩ := small_real e he'
  have H := family_tests sf hf hg rec lim ψ.val.continuous ψ.val.hasCompactSupport he hτ
  filter_upwards [hδ.eventually H] with n hn
  have hsmall := hn (δ n) rfl (hd n) n j
  let D := sequenceLaw sf hf (p:=p) hd n
  haveI : IsProbabilityMeasure D := (p n).probability sf hf (δ n) (hd n)
  have hq : D ≪ (p n).w.P := withDensity_absolutelyContinuous _ _
  have hsub : ∀ᵐ a ∂D, a ∈ {w | ε < |code ((p n).terminal (δ n) j w : Measure ℝ) ψ -
        transformedCode γ f (profileOf (x n w) j) ψ|} →
        a ∈ (p n).testEvent (f:=f) (δ n) ψ.val ε j := by
    filter_upwards [hq.ae_le ((rec n).test_integral hf hg.2 j ψ)] with a ha hw
    change ε < |code ((p n).terminal (δ n) j a : Measure ℝ) ψ - transformedCode γ f (profileOf (x n a) j) ψ| at hw
    change ε ≤ |(∫ y, ψ.val y ∂((p n).terminal (δ n) j a : Measure ℝ)) -
      ∫ y, ψ.val y * Theory06.Vague.transform γ f ((p n).g j a) y|
    rw [ha]
    exact hw.le
  have hreal : D.real ((p n).testEvent (f:=f) (δ n) ψ.val ε j) < τ := hsmall
  have hmeasure : D ((p n).testEvent (f:=f) (δ n) ψ.val ε j) < ENNReal.ofReal τ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top D _)]
    exact ENNReal.ofReal_lt_ofReal_iff hτ.1 |>.mpr hreal
  exact (((measure_mono_ae hsub).trans_lt hmeasure).trans hτ').le

theorem family_tail_tight (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (rec : ∀ n, CutRecord (p n) (x n) (Q n)) (lim : Tendsto Q atTop (𝓝 R))
    (hδ : ∀ n, (δ n:ℝ) ≤ 1/2) :
    ∀ τ : ℝ≥0∞, 0 < τ → ∃ M : ℝ, ∀ᶠ n in atTop,
      sequenceLaw sf hf (p:=p) hd n
        (weightBad (fun n => (p n).terminal (δ n) 0) (fun n => (p n).terminal (δ n) 1) M n) ≤ τ := by
  intro τ hτ
  obtain ⟨e,he,hel⟩ := small_real (τ/2) (ENNReal.half_pos hτ.ne')
  obtain ⟨M,hM,H⟩ := family_tails sf hf hg rec lim he
  refine ⟨M,Eventually.of_forall fun n => ?_⟩
  let D := sequenceLaw sf hf (p:=p) hd n
  haveI : IsProbabilityMeasure D := (p n).probability sf hf (δ n) (hd n)
  have h0 := H (δ n) (hd n) (hδ n) n 0
  have h1 := H (δ n) (hd n) (hδ n) n 1
  have h (j : Fin 2) : D ((p n).tailEvent (δ n) M j) ≤ ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top D _)]
    exact ENNReal.ofReal_le_ofReal (H (δ n) (hd n) (hδ n) n j).le
  change D ((p n).tailEvent (δ n) M 0 ∪ (p n).tailEvent (δ n) M 1) ≤ τ
  exact (measure_union_le _ _).trans ((add_le_add (h 0) (h 1)).trans
    ((add_le_add hel.le hel.le).trans (ENNReal.add_halves τ).le))

theorem family_changed_law (rec : ∀ n, CutRecord (p n) (x n) (Q n)) (n : ℕ) :
    (sequenceLaw sf hf (p:=p) hd n).map (x n) = (Q n : Measure Slice) := by
  have hx := (rec n).past.mono ((p n).w.F.le _) le_rfl
  ext E hE
  rw [Measure.map_apply hx hE,← (rec n).law,Measure.map_apply hx hE]
  exact (p n).past sf hf (δ n) (hd n) ((rec n).past hE)

theorem family_levels (rec : ∀ n, CutRecord (p n) (x n) (Q n)) (n : ℕ) :
    ∀ᵐ a ∂sequenceLaw sf hf (p:=p) hd n, x n a ∈ levels := by
  let D := sequenceLaw sf hf (p:=p) hd n
  have hq : D ≪ (p n).w.P := withDensity_absolutelyContinuous _ _
  filter_upwards [hq.ae_le ((rec n).read 0),hq.ae_le ((rec n).read 1)] with w hw hz
  exact ⟨record_level hw.1 hw.2,record_level hz.1 hz.2⟩

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.family_test_small
#print axioms Unified.AbsorbedSpectral.family_tail_tight
#print axioms Unified.AbsorbedSpectral.family_changed_law
