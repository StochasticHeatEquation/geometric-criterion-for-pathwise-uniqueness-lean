import L43.WUnique

/-! Read both pre-insertion states in the original filtration.
No multiplicity is lost, including at the left end of the whole schedule. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


open Unified.Theory11.BandClosure Unified.DotTakeover
open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {n j : ℕ} {I : Inserts F n} {J : Inserts F j}
    {O : ℝ × ℝ} {X : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage}

variable {A : SegmentLaw Ω} {H : GlobalLaw Ω}

def BeforeBoth (P : Measure Ω) (I : Inserts F n) (J : Inserts F j)
    (t : ℝ≥0) (x y : Law Ω) : Prop :=
  ∃ b d : Law Ω, Measurable[F t] b ∧ Measurable[F t] d ∧ under P b d ∧
    (x =ᵐ[P] fun ω => b ω + impulseAt I ω t) ∧
    (y =ᵐ[P] fun ω => d ω + impulseAt J ω t)

theorem plan_cover (plan : Plan G r T) (hs : s ∈ Ioc 0 T) :
    ∃ z ∈ r, Fits G z ∧ ∃ b, 0 < b ∧ b ≤ z.length ∧ z.cut+b = s := by
  induction plan with
  | start => exact (hs.1.not_ge hs.2).elim
  | @next r z _ _ fit ih =>
    rcases le_or_gt s z.cut with old|later
    · obtain ⟨a,ha,h⟩ := ih ⟨hs.1,old⟩
      exact ⟨a,List.mem_cons_of_mem _ ha,h⟩
    obtain ⟨b,rfl⟩ := exists_add_of_le later.le
    exact ⟨z,List.mem_cons_self,fit,b,by simpa using later,le_of_add_le_add_left hs.2,rfl⟩

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem batch_recover (plan : Plan G r T)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (g : Scheduled F P G r T A H u v (openingMass ξ I) X Y)
    (hy0 : Y 0 =ᵐ[P] openingMass ν J)
    (localRead : ∀ z ∈ r, Fits G z → ∀ w Z, A z (X z.cut) w Z →
      ∀ b, 0 < b → b ≤ z.length →
        BeforeBoth P (FiniteTable.window z.cut z.length I) (FiniteTable.window z.cut z.length J)
          b (Z b) (Y (z.cut+b))) (hs : s ≤ T) :
    BeforeBoth P I J s (X s) (Y s) := by
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with e|e
  · subst s
    rw [g.starts]
    exact ⟨ξ,ν,hx,hy,hi,.rfl,hy0⟩
  obtain ⟨z,hz,hf,b,hb,he,rfl⟩ := plan_cover plan ⟨e,hs⟩
  obtain ⟨w,Z,hw,_,eq,_⟩ := g.sections z hz
  obtain ⟨a,d,ha,hd,h,ex,ey⟩ := localRead z hz hf w Z hw b hb he
  rw [clock_at] at ha hd
  refine ⟨a,d,ha,hd,h,?_,?_⟩
  · rw [← eq b hb he]
    filter_upwards [ex] with ω hw
    rw [hw,FiniteTable.batch,ite_eq_left ⟨hb,he⟩]
  filter_upwards [ey] with ω hw
  rw [hw,FiniteTable.batch,ite_eq_left ⟨hb,he⟩]

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.batch_recover
