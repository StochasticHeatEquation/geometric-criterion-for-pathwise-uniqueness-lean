import MPProject
import MPRep
import MPEnergy
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace AnyRank.MP
open Unified Unified.Conv Unified.Theory10 Unified.Group16Stop
open Delayed
set_option maxHeartbeats 600000

open SheTheorem Unified.Couple.Lip
open OrderChain.Rank (H)
open scoped AnyRank.Stability

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {g : Ω → ℝ → H}

lemma atanRead : Measurable (fun p : H × ℝ => Real.arctan (readH p.1 p.2)) :=
  Real.continuous_arctan.measurable.comp readH_meas

lemma tan_meas : Measurable Real.tan := by
  simp_rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

lemma pairMeas {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (k : A × ℝ → ℝ) (hk : Measurable k)
    {a : X → A} (ha : Measurable a) :
    Measurable (fun z : X × ℝ => k (a z.1,z.2)) :=
  hk.comp ((ha.comp measurable_fst).prodMk measurable_snd)

lemma withCut {A : Type*} [MeasurableSpace A] (k : A × ℝ → ℝ) (hk : Measurable k)
    {a : Ω → ℝ → A} {S : Set ℝ}
    (ha : ∀ r ∈ S, Measurable[F r.toNNReal] (fun ω => a ω r)) (r : ℝ) :
    Measurable[(F r.toNNReal).prod (borel ℝ)] (fun z : Ω × ℝ =>
      S.indicator (fun u => k (a z.1 u,z.2)) r) := by
  by_cases h : r ∈ S
  · simp only [indicator_of_mem h]
    let : MeasurableSpace Ω := F r.toNNReal
    exact pairMeas k hk (ha r h)
  simp only [indicator_of_notMem h]
  exact measurable_const

theorem density (mg : Measurable (Function.uncurry g))
    (ag : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), Measurable[F r.toNNReal] (fun ω => g ω r))
    (hg : Caps.Density P T g) :
    ∃ w : ScalarField Ω, FieldL2 P F T w ∧
      ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ⇑(g ω r) =ᵐ[volume] w r.toNNReal ω := by
  let S := Ioc (0:ℝ) (T:ℝ)
  let f := fun z : Ω × ℝ => S.indicator (fun r => Real.arctan (readH (g z.1 r) z.2))
  have mf : Measurable (Function.uncurry f) := by
    have hm : Measurable (fun p : (Ω × ℝ) × ℝ => (g p.1.1 p.2,p.1.2)) :=
      (mg.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
    have me : MeasurableSet {p : (Ω × ℝ) × ℝ | p.2 ∈ S} := measurable_snd measurableSet_Ioc
    exact (atanRead.comp hm).indicator me
  have bd (z : Ω × ℝ) (r : ℝ) : ‖f z r‖ ≤ Real.pi / 2 := by
    unfold f
    by_cases h : r ∈ S
    · rw [indicator_of_mem h,Real.norm_eq_abs]
      exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
    rw [indicator_of_notMem h,norm_zero]
    positivity
  have hp (r : ℝ) : Measurable[(F r.toNNReal).prod (borel ℝ)] (fun z => f z r) := 
    withCut (a:=g) (F:=F) (fun p => Real.arctan (readH p.1 p.2)) atanRead ag r
  obtain ⟨u,hu,he⟩ := project P mf bd hp
  let w : ScalarField Ω := fun s ω y => Real.tan (u s ω y)
  have hw : PredictableField F w := tan_meas.comp hu
  have eq : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict S, ⇑(g ω r) =ᵐ[volume] w r.toNNReal ω := by
    filter_upwards [he] with ω hω
    filter_upwards [ae_restrict_of_ae hω, ae_restrict_mem (show MeasurableSet S from measurableSet_Ioc)] with r hr h
    filter_upwards [hr h.1,readH_eq (g ω r)] with y hy hy'
    unfold w
    rw [hy,show f (ω,y) r = Real.arctan (readH (g ω r) y) from indicator_of_mem h _,Real.tan_arctan,hy']
  refine ⟨w,⟨hw,?_⟩,eq⟩
  filter_upwards [eq,hg] with ω he' hg'
  exact spaceTime_mem hg'.2 (slice_meas (show Tail.Pred F w from hw) ω) he'
#print axioms density
