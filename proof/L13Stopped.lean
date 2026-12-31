import L13Caps

/- Local stochastic convolutions are evaluated on the ORIGINAL field
   up to a bounded physical clock. Their deterministic-time stopped
   identity turns these integrals into a global equation for the
   truncated multiplier, with no assumption of order. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

def beginAt (σ : Ω → ℝ≥0) (x : Ω → H) (ω : Ω) :=
  if 0 < σ ω then x ω else 0

def capped (σ : Ω → ℝ≥0) (g : Ω → ℝ → H) (ω : Ω) (r : ℝ) :=
  (Ioc (0:ℝ) (σ ω:ℝ)).indicator (g ω) r

def Density (P : Measure Ω) (T : ℝ≥0) (g : Ω → ℝ → H) :=
  ∀ᵐ ω ∂P, Measurable (g ω) ∧ MemLp (g ω) 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ)))

lemma capped_mem (σ : Ω → ℝ≥0) (hg : Density P T g) : Density P T (capped σ g) := by
  filter_upwards [hg] with ω hw
  exact ⟨hw.1.indicator measurableSet_Ioc,hw.2.indicator measurableSet_Ioc.nullMeasurableSet⟩

lemma capped_order (σ : Ω → ℝ≥0) (hg : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
    0 ≤ g ω r ∧ g ω r ≤ k ω r) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      0 ≤ capped σ g ω r ∧ capped σ g ω r ≤ capped σ k ω r := by
  filter_upwards [hg] with ω hw
  filter_upwards [hw] with r hr
  unfold capped
  by_cases h : r ∈ Ioc (0:ℝ) (σ ω:ℝ)
  · rwa [indicator_of_mem h,indicator_of_mem h]
  rw [indicator_of_notMem h,indicator_of_notMem h]
  exact ⟨le_rfl,le_rfl⟩

structure Formula (B : Brownian P F β) (hs : Smooth e) (he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C)
    (T : ℝ≥0) (hD : ValidDomain D) (g : Ω → ℝ → H) (b : ScalarField Ω)
    (X Z : ℝ≥0 → Ω → H) (σ : Ω → ℝ≥0) : Prop where
  start : Z 0 =ᵐ[P] beginAt σ (X 0)
  adapted : ∀ s, s ≤ T → Measurable[F s] (Z s)
  continuous : ∃ z : ℝ≥0 → Refinement.Random P,
    (∀ s, s ≤ T → ⇑(z s) =ᵐ[P] Z s) ∧ ContinuousOn z (Icc 0 T)
  agrees : ∀ t, 0 < t → t ≤ T → ∀ᵐ ω ∂P, t ≤ σ ω → Z t ω = X t ω
  increment : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
    ∃ c : Fin N → Time P, (∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P]
      Innovations.integrand (profile e hs he) (domProof D hD) (stopField (liftTime σ) b) X s t i r) ∧
      Ito (profile e hs he) (driver B hs he) s t c
        (innovation (heat (domProof D hD) s t)
          (fun ω => OrderChain.Spatial.source (domProof D hD) (s:ℝ) (t:ℝ) (capped σ g ω)) (Z s) (Z t))

lemma act_zero (x : H) : OrderChain.Rank.act (fun _ => 0) x = 0 := by
  apply Lp.ext
  filter_upwards [OrderChain.Rank.act_ae (r:=fun _ => 0) (D:=0) measurable_const
    (fun _ => by simp) x,Lp.coeFn_zero ℝ 2 volume] with y hy hz
  rw [hy,hz,zero_mul]
  rfl

lemma Formula.matching (u : Formula B hs he T hD g b X Z σ) (s t : ℝ≥0) (ht : t ≤ T)
    (i : Fin N) (r : ℝ) :
    Innovations.integrand (profile e hs he) (domProof D hD) (stopField (liftTime σ) b) X s t i r =ᵐ[P]
      Innovations.integrand (profile e hs he) (domProof D hD) (stopField (liftTime σ) b) Z s t i r := by
  by_cases hr : r ∈ Ioc (s:ℝ) (t:ℝ)
  · have hp := Real.toNNReal_pos.mpr (lt_of_le_of_lt s.coe_nonneg hr.1)
    have hd := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    filter_upwards [u.agrees _ hp hd] with ω hw
    by_cases hk : r.toNNReal ≤ σ ω
    · simp only [Innovations.integrand,hw hk]
    have hn : ¬(0 < r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω) :=
      fun a => hk (WithTop.coe_le_coe.mp a.2)
    simp only [Innovations.integrand,ite_eq_left hr,stopField,ite_eq_right hn,mul_zero,zero_mul,act_zero]
  exact ae_of_all _ fun ω => by simp only [Innovations.integrand,ite_eq_right hr]

theorem Formula.equation (u : Formula B hs he T hD g b X Z σ) (hg : Density P T g) :
    Equation B hs he T hD (capped σ g) (stopField (liftTime σ) b) Z := by
  refine ⟨u.adapted,?_,u.continuous,capped_mem σ hg,?_⟩
  · intro s h
    obtain ⟨z,hz,_⟩ := u.continuous
    exact (Lp.memLp _).ae_eq (hz s h)
  intro s t h ht
  obtain ⟨c,hc,hi⟩ := u.increment s t h ht
  refine ⟨c,?_,hi⟩
  intro i
  filter_upwards [hc i] with r hr
  exact hr.trans (u.matching s t ht i r)

end AnyRank.Caps
#check AnyRank.Caps.Formula.equation
#print axioms AnyRank.Caps.Formula.equation
