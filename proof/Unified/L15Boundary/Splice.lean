import Unified.DotTakeover.Zoom18.SplicedTerminal
import SpliceProjection

/-! The same coupling controls both signs of the covariance. The heat
calculation is an inequality uniform in the whole short-ratio window. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ

local notation "Quad" => ((FM × FM) × (FM × FM))
variable {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {Φ : FM → ℝ} {A A' B B' : S → FM} {π ξ : FM}
    {k M c D θ R s r x y : ℝ}

/-- Reversing the product estimate only reverses the two differences. -/
theorem splice_abs (hm : 0 ≤ M) (hc : 0 < c) (ht : 0 < θ) (hr : 0 ≤ R)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (reg : spectralHolder Φ D θ)
    (left : spliceSide Q Φ π A A' M c R) (right : spliceSide Q Φ ξ B B' M c R) :
    |(∫ w, Φ (A w) * Φ (B w) ∂Q) - (∫ w, Φ (A' w) * Φ (B' w) ∂Q)| ≤
      3*spliceC D M * Real.exp (-(spliceRate c θ*R)) * (decorWeight π+decorWeight ξ) := by
  refine abs_sub_le_iff.mpr ⟨spliceCovariance hm hc ht hr dom reg left right,?_⟩
  have bridge (ν : FM) : M*strongWeight ν ≤ spliceC D M*decorWeight ν :=
    (mul_le_mul_of_nonneg_left (strongLe ν) hm).trans
      (mul_le_mul_of_nonneg_right (spliceCovers D hm) (decorWeightNonneg _))
  refine spliceProductBound (Real.exp_pos _) left.2.1 left.1 right.2.1 right.1
    ?_ ?_ (left.2.2.1.trans (bridge π)) (right.2.2.2.1.trans (bridge ξ))
  · have e (w : S) : (Φ (A' w)-Φ (A w))^2 = (Φ (A w)-Φ (A' w))^2 := by ring
    simp_rw [e]
    exact spliceSquared hm hc ht hr dom reg left
  · have e (w : S) : (Φ (B' w)-Φ (B w))^2 = (Φ (B w)-Φ (B' w))^2 := by ring
    simp_rw [e]
    exact spliceSquared hm hc ht hr dom reg right

def budget (k M : ℝ) : ℝ := 1 + 2*M + 32*(2:ℝ)^k

def Single (L : Measure FM) (π : FM) (Φ : FM → ℝ) (s r k M x : ℝ) : Prop :=
  Integrable (fun ν => Φ (focus r k x ν)^2) L ∧
  (∫ ν, Φ (focus r k x ν)^2 ∂L) ≤ M * wide 128 (focus s k x π)^2 ∧
  Integrable (fun ν => heatMoment (focus r k x ν) 128) L ∧
  (∫ ν, heatMoment (focus r k x ν) 128 ∂L) ≤
    (4*2^k) * heatMoment (focus s k x π) 128

set_option maxHeartbeats 750000 in
theorem side_of_single [IsProbabilityMeasure Q] {L : Measure FM} (hm : 0 ≤ M)
    (mf : Measurable Φ) (ma : Measurable A) (ma' : Measurable A')
    (ea : Q.map A = L.map (focus r k x)) (eq : Q.map A' = Q.map A)
    (one : Single L π Φ s r k M x) (cost : priceAt Q A A' (sidePrice π s k x y)) :
    spliceSide Q Φ (focus s k x π) A A' (budget k M) (1/2048) (|x-y|^2/s) := by
  obtain ⟨i,b,j,d⟩ := one
  let ν := focus s k x π
  have mv := focusMeas r k x
  have ms : Measurable (fun ν => Φ ν ^ 2) := mf.pow_const _
  have mw : Measurable (fun ν : FM => heatMoment ν 128) := heatMomentMeas (by norm_num)
  have si := imageFinite ma mv ms ea i
  have wi := imageFinite ma mv mw ea j
  obtain ⟨si',se⟩ := replica ms ma ma' eq si
  obtain ⟨wi',we⟩ := replica mw ma ma' eq wi
  have pk : 0 < (2:ℝ)^k := by positivity
  have t := heatMomentNonneg ν 256
  have n : 0 ≤ strongWeight ν := by
    have := heatMomentNonneg ν 1
    unfold strongWeight
    positivity
  have sq : (∫ w, Φ (A w)^2 ∂Q) ≤ budget k M * strongWeight ν := by
    refine (imageMean ma mv ms ea).trans_le (b.trans ?_)
    exact (mul_le_mul_of_nonneg_left (spectralSquareStrong ν) hm).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold budget; linarith) n)
  have wt : (∫ w, heatMoment (A w) 128 ∂Q) ≤ (4*2^k) * (4*heatMoment ν 256) :=
    (imageMean ma mv mw ea).trans_le (d.trans (mul_le_mul_of_nonneg_left
      (scaleWide ν (by norm_num : (128:ℝ) ∈ Icc (64:ℝ) 256)) (by positivity)))
  refine ⟨(memLp_two_iff_integrable_sq (mf.comp ma).aestronglyMeasurable).mpr si,
    (memLp_two_iff_integrable_sq (mf.comp ma').aestronglyMeasurable).mpr si',
    sq,se.trans_le sq,((integrable_const _).add wi).add wi',?_,cost.1,cost.2.trans ?_⟩
  · rw [integral_add (f := fun w => 1+heatMoment (A w) 128)
      ((integrable_const (1:ℝ)).add wi) wi', integral_add (integrable_const (1:ℝ)) wi,
      integral_const,probReal_univ,one_smul,we]
    change _ ≤ budget k M * (1 + heatMoment ν 256)
    unfold budget
    nlinarith only [wt,hm,pk,t,mul_nonneg hm t]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 4*2^k ≤ budget k M by unfold budget; linarith) (Real.exp_pos _).le) t

/-- Covariance evaluated in the law of a single output state, with both
zoomed observations on that same state. -/
def covAt (L : Measure FM) (Φ : FM → ℝ) (r k x y : ℝ) :=
  (∫ ν, Φ (focus r k x ν) * Φ (focus r k y ν) ∂L) -
    (∫ ν, Φ (focus r k x ν) ∂L) * (∫ ν, Φ (focus r k y ν) ∂L)

def covCost (π : FM) (s k x y C c : ℝ) :=
  C * Real.exp (-(c * (|x-y|^2/s))) *
    (decorWeight (focus s k x π) + decorWeight (focus s k y π))

theorem covCost_nonneg (π : FM) (s k x y : ℝ) {C : ℝ} (hC : 0 ≤ C) (c : ℝ) :
    0 ≤ covCost π s k x y C c :=
  mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
    (add_nonneg (decorWeightNonneg _) (decorWeightNonneg _))

theorem covAt_dirac (π : FM) (mf : Measurable Φ) (r k x y : ℝ) :
    covAt (Measure.dirac π) Φ r k x y = 0 := by
  have a : Measurable (fun ν => Φ (focus r k x ν)) := mf.comp (focusMeas r k x)
  have b : Measurable (fun ν => Φ (focus r k y ν)) := mf.comp (focusMeas r k y)
  have ab : Measurable (fun ν => Φ (focus r k x ν) * Φ (focus r k y ν)) := a.mul b
  rw [covAt, integral_dirac' _ _ ab.stronglyMeasurable,
    integral_dirac' _ _ a.stronglyMeasurable, integral_dirac' _ _ b.stronglyMeasurable, sub_self]

set_option maxHeartbeats 1100000 in
theorem covAt_of_replacements {L : Measure FM} (hs : 0 < s) (hm : 0 ≤ M)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < θ) (reg : spectralHolder Φ D θ)
    (left : Single L π Φ s r k M x) (right : Single L π Φ s r k M y)
    (rep : replacements L r k x y (sidePrice π s k x y) (sidePrice π s k y x)) :
    |covAt L Φ r k x y| ≤
      covCost π s k x y (3*spliceC D (budget k M)) (spliceRate (1/2048) θ) := by
  obtain ⟨Q,q,e,b,u,v⟩ := rep
  have ex : Q.map (fun z => z.1.1) = L.map (focus r k x) := by
    have a := congrArg Measure.fst e
    change (Q.map Prod.fst).map Prod.fst = _ at a
    rw [Measure.map_map measurable_fst measurable_fst] at a
    exact a.trans (Measure.fst_map_prodMk (focusMeas _ _ _) (focusMeas _ _ _))
  have ey : Q.map (fun z => z.1.2) = L.map (focus r k y) := by
    have a := congrArg Measure.snd e
    change (Q.map Prod.fst).map Prod.snd = _ at a
    rw [Measure.map_map measurable_snd measurable_fst] at a
    exact a.trans (Measure.snd_map_prodMk (focusMeas _ _ _) (focusMeas _ _ _))
  have prod : Q.map (fun z => (z.2.1,z.2.2)) =
      (Q.map (fun z => z.1.1)).prod (Q.map (fun z => z.1.2)) := by
    rw [ex,ey]
    exact b
  have ma : Measurable (fun z : Quad => z.1.1) := measurable_fst.fst
  have mb : Measurable (fun z : Quad => z.1.2) := measurable_fst.snd
  have : IsProbabilityMeasure (Q.map (fun z => z.1.1)) :=
    (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map (fun z => z.1.2)) :=
    (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr inferInstance
  have ma' : Measurable (fun z : Quad => z.2.1) := measurable_snd.fst
  have mb' : Measurable (fun z : Quad => z.2.2) := measurable_snd.snd
  have ea : Q.map (fun z => z.2.1) = Q.map (fun z => z.1.1) := by
    rw [← Measure.fst_map_prodMk ma' mb',prod,Measure.fst_prod]
  have eb : Q.map (fun z => z.2.2) = Q.map (fun z => z.1.2) := by
    rw [← Measure.snd_map_prodMk ma' mb',prod,Measure.snd_prod]
  have lx := side_of_single hm mf ma ma' ex ea left u
  have ly := side_of_single hm mf mb mb' ey eb right v
  rw [abs_sub_comm y x] at ly
  have bd := splice_abs (M := budget k M) (c := 1/2048)
    (by unfold budget; positivity) (by norm_num) ht
    (by positivity : 0 ≤ |x-y|^2/s) dom reg lx ly
  rw [independentProduct mf ma mb ma' mb' prod] at bd
  have mp : Measurable (fun z : FM × FM => Φ z.1 * Φ z.2) :=
    (mf.comp measurable_fst).mul (mf.comp measurable_snd)
  have ep := imageMean measurable_fst (pairMeas r k x y) mp e
  have ax := imageMean ma (focusMeas r k x) mf ex
  have ay := imageMean mb (focusMeas r k y) mf ey
  unfold covAt
  rw [← ax,← ay]
  change (∫ z, Φ z.1.1 * Φ z.1.2 ∂Q) =
    (∫ ν, Φ (focus r k x ν) * Φ (focus r k y ν) ∂L) at ep
  rw [← ep]
  exact bd

end SHEUnified.BoundaryFive
