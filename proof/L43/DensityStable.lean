import L43.DensityPiece

/-! Full stable comparison for the moving graph and the two densities. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 Unified.DotTakeover
open Unified.Theory11.BandClosure
open Unified.Theory10.Window
open Unified.Theory11.Merge43 (Backward)
open scoped Unified.Conv
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S s t l h : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Law Ω} {q r : Emission Ω} {I : ℝ × ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory07.Killing (Wiener)
open DensityCut
variable {z : Stage} {w : Field Ω} {Z : State Ω} {W : WhiteNoise P F}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem density_absent (plan : Plan G steps T)
    (h : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, q (ω,p) = 0) :
    Signed43.NoLoad P steps (densityLoad q) := by
  intro z hz s h' φ _
  filter_upwards [h] with ω hw
  change (∫ p, afterSource z.cut q (ω,p) * (openInterval z.domain).test Wiener s φ p
      ∂box s univ) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [ae_mono (box_mono (h'.2.trans (plan.le hz)) univ) hw] with p hp
  simp [afterSource,hp]

include hu hb in
theorem density_against_free (plan : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (src : GraphSource F P T G q r)
    (g : StableEvolution D none T c v ν (originalSources (.density .empty r src.right)) Y) :
    ∃ u X, Scheduled F P G steps T (densityLaw D c q) (withLoad D c (densityLoad q))
      u v ξ X Y := by
  have hν : Y 0 =ᵐ[P] ν := by
    apply opening_state_eq D g
    intro φ _ _ _
    exact opening_density_read (T := T) (F := F) (ξ := ν) none r src.right.meas
      ((ae_restrict_mem (μ := timeSpace) (measurableSet_Ioc.prod MeasurableSet.univ)).mono
        fun p hp => src.right.known p.1 hp.1.2 p.2) (by simp [spatialDomain]) φ
  have h0 : under P ξ (Y 0) := by
    filter_upwards [hi,hν] with ω e h
    rwa [h]
  refine schedule plan hx h0 hs ?_ ?_ ?_
  · exact fun z _ le _ _ e w Z => forced_append D (z := z) e le w Z
  · exact fun z hz _ _ _ _ => density_absolute D hu hb (z := z) (plan.le hz) pc hL hbound
  exact fun z hz fit _ => density_piece D hu hb (plan.le hz) fit pc hL hbound src g

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem density_unique {w' : Field Ω} {Z' : State Ω} {A B : GlobalLaw Ω}
    (plan : Plan G steps T)
    (g : Scheduled F P G steps T (densityLaw D c q) A u w ξ X Z)
    (f : Scheduled F P G steps T (densityLaw D c q) B v w' ν Y Z') (e : ξ =ᵐ[P] ν) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
    (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
      u p.1 ω p.2.1 = v p.1 ω p.2.1) ∧ ∀ s ≤ T, X s =ᵐ[P] Y s := by
  have one : ∀ z ∈ steps, ∀ x y b d H K, x =ᵐ[P] y → densityLaw D c q z x b H →
      densityLaw D c q z y d K →
      (∀ᵐ ω ∂P, ∀ᵐ p ∂box z.length univ, b p.1 ω p.2 = d p.1 ω p.2) ∧
        ∀ s ≤ z.length, H s =ᵐ[P] K s := by
    rintro z _ x y b d H K ht ⟨_,hb⟩ ⟨_,hd⟩
    exact evolution_unique (Shift.prm D z.cut) hb hd ht
  obtain ⟨eq,he⟩ := scheduled_unique plan g f e one
  exact ⟨eq,predictable_equal_at_atoms D g.pred f.pred eq,he⟩

include hu hb in
theorem stable_density (plan : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (src : GraphSource F P T G q r) :
    ∃ u v X Y, StableEvolution D none T c v ν (originalSources (.density .empty r src.right)) Y ∧
      Scheduled F P G steps T (densityLaw D c q) (withLoad D c (densityLoad q)) u v ξ X Y ∧
      (∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω) ∧
      ((∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, q (ω,p) = 0) →
        Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Signed43.MassLaw P F (stable45 D) G steps T c u ξ X) ∧
      (∀ v' Y', StableEvolution D none T c v' ν
        (originalSources (.density .empty r src.right)) Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, v p.1 ω p.2 = v' p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          v p.1 ω p.2.1 = v' p.1 ω p.2.1) ∧ ∀ s ≤ T, Y s =ᵐ[P] Y' s) ∧
      ∀ u' v' X' Y', Scheduled F P G steps T (densityLaw D c q) (withLoad D c (densityLoad q))
        u' v' ξ X' Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = u' p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          u p.1 ω p.2.1 = u' p.1 ω p.2.1) ∧ ∀ s ≤ T, X s =ᵐ[P] X' s := by
  have data := zero_left (0,1) hy src.right src.sqRight
    (src.order.mono fun _ hw => hw.mono fun _ e => e.1.trans e.2.1)
  obtain ⟨_,v,_,Y,_,hv,_⟩ := Signed43.density D hu hb data pc hL hbound
  obtain ⟨u,X,g⟩ := density_against_free D hu hb plan pc hL hbound hx hi hs src hv
  refine ⟨u,v,X,Y,hv,g,g.through D hv.2.1.1,
    fun h => Signed43.stable_regular D plan pc g (density_absent plan h),?_,
    fun _ _ _ _ e => density_unique D plan g e .rfl⟩
  intro v' Y' h
  obtain ⟨he,hY⟩ := evolution_unique D hv h .rfl
  exact ⟨he,predictable_equal_at_atoms D hv.2.1.1 h.2.1.1 he,hY⟩

end Unified.Theory11.Restart43
