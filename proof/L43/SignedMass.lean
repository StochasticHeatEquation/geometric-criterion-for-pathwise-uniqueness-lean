import L43.SignedExp

/-! The dominating process may have sources. No moment of its source
or initial mass enters the source-free killed field conclusion. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Signed43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 Unified.DotTakeover
open Unified.Theory11.BandClosure Unified.Theory11.Restart43
open Unified.Theory10.Window
open Unified.Theory11.Merge43 (Backward)
open scoped Unified.Conv
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Law Ω} {q r : Emission Ω} {I : ℝ × ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {R : Noise45 Ω} {A : Calendar45} {W : WhiteNoise P F}
    {C : SegmentLaw Ω} {E : Stage → ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}

def MassLaw (P : Measure Ω) (F : Filtration ℝ≥0 m) (R : Noise45 Ω)
    (G : Set (ℝ≥0 × ℝ)) (steps : List Stage) (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Law Ω) (X : ℝ≥0 → Law Ω) : Prop :=
  ∃ A, Checked45 P F R G steps T c u ξ X A ∧
    Supermartingale (regular45 X T) F P ∧
    (∀ ω s, 0 ≤ regular45 X T s ω) ∧
    (∀ ω, IsCadlag (fun s => regular45 X T s ω)) ∧
    ∀ t ≤ T, (P[regular45 X T t | F 0] =ᵐ[P] fun ω =>
      ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ G} ∂(ξ ω).toMeasure) ∧
      ∃ K, At45 P F R G T c u ξ X A t K ∧ Martingale (plus45 ξ (A.weight t) K) F P

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem checked_mass (g : Checked45 P F R G steps T c u ξ X A) :
    MassLaw P F R G steps T c u ξ X := by
  refine ⟨A,g,g.regular.massVersionSuper,g.regular.nonneg,g.regular.cadlag,?_⟩
  intro t ht
  obtain ⟨K,h⟩ := g.terminal t ht
  exact ⟨g.survival ht,K,h,h.law.mart⟩

def NoLoad (P : Measure Ω) (steps : List Stage)
    (E : Stage → ℝ≥0 → (ℝ → ℝ) → Ω → ℝ) :=
  ∀ z ∈ steps, ∀ s ∈ Ioc z.cut z.last, ∀ φ, BTest φ → E z s φ =ᵐ[P] 0

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem empty_load (steps : List Stage) : NoLoad P steps (tableLoad (noneInserted F)) := by
  intro z _ s _ φ _
  filter_upwards with ω
  simp [tableLoad,impulseRead]

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem empty_opening (ξ : Law Ω) : openingMass ξ (noneInserted F) = ξ := by
  funext ω
  simp [openingMass,impulseAt]

theorem white_regular (plan : Plan G steps T) (pc : PredictableField F c)
    (s : Scheduled F P G steps T C (WhiteLoad W c E) u v ξ X Y) (h : NoLoad P steps E)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P) (hr : Root45 P 2 T c v) :
    MassLaw P F (WhiteRead45 W) G steps T c u ξ X := by
  have he : Tests45 P (WhiteRead45 W) steps c u X := by
    intro z hz t ht φ hm hb
    obtain ⟨J,hj,he⟩ := s.absolute z hz t ht φ ⟨hm,1,hb⟩
    refine ⟨J,hj,?_⟩
    filter_upwards [he,h z hz t ht φ ⟨hm,1,hb⟩] with ω hω h0
    simpa only [h0,Pi.zero_apply,add_zero] using hω
  obtain ⟨A,hA⟩ := plan.white_checked45 he s.known s.adapted (by rw [s.starts])
    (by simpa only [s.starts] using s.supported 0 bot_le) pc s.pred hi s.fields hr
  exact checked_mass hA

theorem stable_regular (plan : Plan G steps T) (pc : PredictableField F c)
    (s : Scheduled F P G steps T C (withLoad D c E) u v ξ X Y) (h : NoLoad P steps E)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P) (hr : Root45 P a.val T c v) :
    MassLaw P F (stable45 D) G steps T c u ξ X := by
  have he : Tests45 P (stable45 D) steps c u X := by
    intro z hz t ht φ hm hb
    obtain ⟨J,hj,he⟩ := s.absolute z hz t ht φ hm 1 hb
    let f := (openInterval z.domain).test Wiener t φ
    have eq : absoluteMark z.cut t univ c u f =
        Local16.driver (fun ω q y => segment45 z.cut t c u f q ω y) := by
      have hU : ∀ s ω y, y ∉ (univ : Set ℝ) → c s ω y = 0 :=
        fun _ _ _ hn => (hn (mem_univ _)).elim
      rw [absoluteMark,Unified.Theory10.weighted,driver45 hU]
      funext p
      by_cases hq : z.cut < p.2.1
      · have hq' : 0 < p.2.1 := lt_of_le_of_lt bot_le hq
        simp [Stable.futureSet,indicator,hq,hq',Local16.driver,segment45,integrand45]
      simp [Stable.futureSet,indicator,hq,Local16.driver,segment45]
    change Compensated D (absoluteMark z.cut t univ c u f) J at hj
    rw [eq] at hj
    refine ⟨J,hj,?_⟩
    filter_upwards [he,h z hz t ht φ ⟨hm,1,hb⟩] with ω hω h0
    simpa only [h0,Pi.zero_apply,add_zero] using hω
  obtain ⟨A,hA⟩ := plan.stable_checked45 he s.known s.adapted (by rw [s.starts])
    (by simpa only [s.starts] using s.supported 0 bot_le) pc s.pred hi s.fields hr
  exact checked_mass hA

end Unified.Theory11.Signed43
