import L43.DensityWhite

/-! Zero extension on the whole graph, including a common event
at all actual marked points of the Poisson noise. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {steps : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


open DensityCut
variable {q r : Emission Ω} {O : Option (ℝ × ℝ)} {hO : ValidDomain O}
    {w : ScalarField Ω} {Z : State Ω}

variable {C : SegmentLaw Ω} {H : GlobalLaw Ω}
open Classical

def ZeroSection (P : Measure Ω) (C : SegmentLaw Ω) : Prop :=
  ∀ z η w Z, C z η w Z → ∀ᵐ ω ∂P, ∀ᵐ p ∂box z.length univ,
    p.2 ∉ (openInterval z.domain).V → w p.1 ω p.2 = 0

def Outside (P : Measure Ω) (G : Set (ℝ≥0 × ℝ)) (T : ℝ≥0) (u : ScalarField Ω) :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, p ∉ G → u p.1 ω p.2 = 0

def markedOutside (D : MarkedPRM a P F) (G : Set (ℝ≥0 × ℝ)) (T : ℝ≥0)
    (u : ScalarField Ω) :=
  ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
    (p.1,p.2.1) ∉ G → u p.1 ω p.2.1 = 0

theorem graph_meas (hp : Plan G steps T) :
    MeasurableSet ((Ioc 0 T ×ˢ (univ : Set ℝ)) ∩ G) := by
  induction hp with
  | start => simp
  | @next r z hp hlen fit ih =>
    have he : ((Ioc 0 z.last ×ˢ (univ : Set ℝ)) ∩ G) =
        ((Ioc 0 z.cut ×ˢ (univ : Set ℝ)) ∩ G) ∪
        (Ioc z.cut z.last ×ˢ (openInterval z.domain).V) := by
      ext ⟨s,y⟩
      simp only [mem_inter_iff,mem_union,mem_prod,mem_univ,and_true]
      constructor
      · rintro ⟨ht,hy⟩
        by_cases hs : s ≤ z.cut
        · exact Or.inl ⟨⟨ht.1,hs⟩,hy⟩
        have hl : s ∈ Ioc z.cut z.last := ⟨lt_of_not_ge hs,ht.2⟩
        exact Or.inr ⟨hl,(fit.inside s hl y).mp hy⟩
      rintro (⟨ht,hy⟩|⟨ht,hy⟩)
      · exact ⟨⟨ht.1,ht.2.trans le_self_add⟩,hy⟩
      exact ⟨⟨lt_of_le_of_lt bot_le ht.1,ht.2⟩,(fit.inside s ht y).mpr hy⟩
    rw [he]
    exact ih.union (measurableSet_Ioc.prod (openInterval z.domain).opened.measurableSet)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem Scheduled.outside (s : Scheduled F P G steps T C H u v ξ X Y)
    (hp : Plan G steps T) (hz : ZeroSection P C) : Outside P G T u := by
  let w : ScalarField Ω := fun t ω x => if (t,x) ∈ G then u t ω x else 0
  have he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = w p.1 ω p.2 := by
    refine (on_plan (u := u) (v := w) (X := X) (Y := X) hp .rfl ?_).1
    intro z h _
    obtain ⟨b,Z,hb,_,_,eq⟩ := s.sections z h
    refine ⟨?_,fun _ _ _ => .rfl⟩
    filter_upwards [hz _ _ _ _ hb] with ω hw
    filter_upwards [hw,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p e ht
    by_cases hx : (z.cut+p.1,p.2) ∈ G
    · simp [w,hx]
    have h' : z.cut+p.1 ∈ Ioc z.cut z.last :=
      ⟨lt_add_of_pos_right _ ht.1.1,add_le_add_right ht.1.2 _⟩
    have hn := mt (((hp.stageInfo z h).2.inside _ h' p.2).mpr) hx
    simp only [w,ite_eq_right hx,← eq p.1 ht.1.1 ht.1.2,e hn]
  filter_upwards [he] with ω hw
  filter_upwards [hw] with p ep hn
  simpa [w,hn] using ep

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Outside.at_marks (D : MarkedPRM a P F) (hp : Plan G steps T)
    (hu : PredictableField F u) (e : Outside P G T u) : markedOutside D G T u := by
  let R := (Ioc 0 T ×ˢ (univ : Set ℝ)) ∩ G
  let w : ScalarField Ω := fun t ω x => if (t,x) ∈ R then u t ω x else 0
  have hw : PredictableField F w := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
      (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
    have hh : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
    exact Measurable.ite ((ht.prodMk measurable_snd) (graph_meas hp)) hh measurable_const
  have h : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = w p.1 ω p.2 := by
    filter_upwards [e] with ω hω
    filter_upwards [hω,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p he ht
    by_cases hg : p ∈ G
    · exact (ite_eq_left (show (p.1,p.2) ∈ R from ⟨ht,hg⟩)).symm
    simp [w,R,hg,he hg]
  filter_upwards [predictable_equal_at_atoms D hu hw h] with ω he p hN hT hn
  rw [he p hN hT]
  simp [w,R,hn]

end Unified.Theory11.Restart43
