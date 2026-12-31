import Unified.DotTakeover.DS5Shared

/-! Transport strictly positive conditional variance along equality of the joint
    law alone. The starting realization does not require a standard Borel core. -/
noncomputable section
universe v w
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Unified Unified.Couple Unified.Stable SheTheorem
namespace DS5.Detection
set_option maxHeartbeats 570000

variable {Ω : Type v} {N : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Δ : Type w} {U : MeasurableSpace Δ} [d : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {I : Type*} [Countable I] {K : Ω → I → ℝ} {V : Ω → ℝ}
  {J : Δ → I → ℝ} {T : Δ → ℝ}

theorem transported_variance (mv : Measurable V) (mk : Measurable K)
    (mt : Measurable T) (mj : Measurable J)
    (hn : N ≤ m) (hk : MeasurableSpace.comap K inferInstance ≤ N)
    (hu : U ≤ d) (hj : MeasurableSpace.comap J inferInstance ≤ U)
    (hc : U ≤ augment Q (MeasurableSpace.comap J inferInstance))
    (eq : P.map (fun x => (arctan (V x),K x)) = Q.map (fun x => (arctan (T x),J x)))
    (hp : 0 < ∫ ω, condVar N (arctan ∘ V) P ω ∂P) :
    0 < ∫ ω, condVar U (arctan ∘ T) Q ω ∂Q := by
  let B := arctan ∘ T
  let A := arctan ∘ V
  have hb : MemLp B 2 Q := atan_L2 mt
  have ha : MemLp A 2 P := atan_L2 mv
  rw [condVar,integral_condExp hu]
  change 0 < ∫ ω, (B ω - Q[B | U] ω)^2 ∂Q
  by_contra! le
  have hz := (zero_sq_iff hb (hb.condExp one_le_two)).mp
    (le_antisymm le (integral_nonneg (fun ω => sq_nonneg _)))
  obtain ⟨g,mg,hg⟩ := factor_input hu hj hc
    (show Measurable[U] (Q[B | U]) from stronglyMeasurable_condExp.measurable)
  have hpair : ∀ᵐ z ∂P.map (fun x => (arctan (V x),K x)), z.1 = g z.2 := by
    rw [eq]
    exact (ae_map_iff ((continuous_arctan.measurable.comp mt).prodMk mj).aemeasurable
      (measurableSet_eq_fun measurable_fst (mg.comp measurable_snd))).mpr (hz.trans hg)
  have he : A =ᵐ[P] g ∘ K :=
    ae_of_ae_map ((continuous_arctan.measurable.comp mv).prodMk mk).aemeasurable hpair
  have hme : Measurable[N] (g ∘ K) :=
    mg.comp (Measurable.of_comap_le hk)
  have same : A =ᵐ[P] P[A|N] := by
    have hi := (ha.integrable one_le_two).congr he
    have hx := condExp_congr_ae (m:=N) he
    rw [condExp_of_stronglyMeasurable hn hme.stronglyMeasurable hi] at hx
    exact he.trans hx.symm
  rw [condVar,integral_condExp hn] at hp
  exact hp.ne ((zero_sq_iff ha (ha.condExp one_le_two)).mpr same).symm

variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
  {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}

theorem white_of_detection (h : Gaussian.Solution W γ μ Z u)
    (hp : detected P (whiteInput W) Z) :
    WhiteSeparation.{w} γ μ ∧ ¬ Gaussian.PathwiseUnique.{w} γ μ := by
  obtain ⟨Δ,d,Q,hQ,G,hc,hr,V,A,x,hco,k,he⟩ := JointTransport.transfer_core_mass_white.{w} h
  have hh := transported_variance (mass_meas h.paths.adapted) (measurable_whiteCode W)
    (mass_meas k.paths.adapted) (measurable_whiteCode V) (whiteInput_le W) (whiteCode_le W)
    (whiteInput_le V) (whiteCode_le V) (whiteInput_le_augment V) he hp
  have sep := white_variance hco k hh
  exact ⟨sep,sep.not_unique⟩

theorem jump_of_detection (h : LocalSolution D γ μ Z u)
    (hp : detected P (augment P (allCounts D)) Z) :
    JumpSeparation.{w} a γ μ ∧ ¬ JumpPathwiseUnique.{w} a γ μ := by
  rw [← full_count_input D] at hp
  obtain ⟨Δ,d,Q,hQ,G,hc,hr,J,A,x,hco,k,he⟩ := JointTransport.transfer_core_mass_mark.{w} h
  have hh := transported_variance (mass_meas h.paths.adapted) (measurable_jumpCode D)
    (mass_meas k.paths.adapted) (measurable_jumpCode J) (jumpInput_le D) (jumpCode_le D)
    (jumpInput_le J) (jumpCode_le J) (jumpInput_le_augment J) he hp
  have sep := jump_variance hco k hh
  exact ⟨sep,sep.not_unique⟩

def WhiteDetection (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∃ (T : Type v) (e : MeasurableSpace T) (M : Measure T) (_ : IsProbabilityMeasure M)
    (G : Filtration ℝ≥0 e) (_ : G.IsRightContinuous) (_ : G.IsComplete M)
    (V : WhiteNoise M G) (A : Paths.Process T) (x : Paths.Field T),
    Gaussian.Solution V γ μ A x ∧ detected M (whiteInput V) A

def MarkDetection (a : Index) (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∃ (T : Type v) (e : MeasurableSpace T) (M : Measure T) (_ : IsProbabilityMeasure M)
    (G : Filtration ℝ≥0 e) (_ : G.IsRightContinuous) (_ : G.IsComplete M)
    (J : MarkedPRM a M G) (A : Paths.Process T) (x : Paths.Field T),
    LocalSolution J γ μ A x ∧ detected M (augment M (allCounts J)) A

theorem white_separation (h : ∀ ν : FiniteMeasure ℝ, ν ≠ 0 → WhiteDetection.{v} γ ν) :
    ∀ ν : FiniteMeasure ℝ, ν ≠ 0 → WhiteSeparation.{w} γ ν ∧ ¬ Gaussian.PathwiseUnique.{w} γ ν := by
  intro ν hn
  obtain ⟨T,e,M,pr,G,rc,co,V,A,x,s,hp⟩ := h ν hn
  exact white_of_detection s hp

theorem jump_separation (h : ∀ ν : FiniteMeasure ℝ, ν ≠ 0 → MarkDetection.{v} a γ ν) :
    ∀ ν : FiniteMeasure ℝ, ν ≠ 0 → JumpSeparation.{w} a γ ν ∧ ¬ JumpPathwiseUnique.{w} a γ ν := by
  intro ν hn
  obtain ⟨T,e,M,pr,G,rc,co,J,A,x,s,hp⟩ := h ν hn
  exact jump_of_detection s hp

#print axioms white_separation
#print axioms jump_separation
#print axioms transported_variance
#print axioms white_of_detection
#print axioms jump_of_detection
end DS5.Detection
