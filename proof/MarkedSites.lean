import ClearAgreement
import Actual.PointLaw

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

variable {A : Set ℝ}

def activeSites (n : ℕ) (A : Set ℝ) (i : sites n) : ℝ :=
  A.indicator (fun _ => 1) ((1/(n:ℝ))*i.val + (1/(n:ℝ))/2)

theorem active_binary (n : ℕ) (A : Set ℝ) (i : sites n) :
    activeSites n A i = 0 ∨ activeSites n A i = 1 := by
  unfold activeSites indicator
  split <;> simp

def markedModel (A : Set ℝ) (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :=
  latticeModel hn (activeSites n A) (active_binary n A) hξ hg hg'

theorem model_cell (A : Set ℝ) (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (i : sites n) :
    let L := markedModel A hn hξ hg hg'
    Ico (Unified.Theory11.cell L i) (Unified.Theory11.cell L i + L.l) = tile n i.val := by
  simp [markedModel,latticeModel,Unified.Theory11.cell,tile,div_eq_mul_inv,add_mul]

theorem marked_coeff (A : Set ℝ) (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (i : sites n) {y : ℝ} (hy : y ∈ tile n i.val) (v : ℝ) :
    let L := markedModel A hn hξ hg hg'
    L.e i * L.b v = Couple.shifted A ξ γ (midpoint n y) v := by
  have he := (tile_iff hn _ _).mp hy
  have e : midpoint n y = 1/(n:ℝ)*i.val + (1/(n:ℝ))/2 := by unfold midpoint; rw [he]
  dsimp only [markedModel,latticeModel,activeSites,Couple.shifted,sigma0]
  rw [e]
  unfold indicator
  split <;> simp

def commonStrip (T : ℝ≥0) (R : ℝ) : Strip where
  T := Ioc 0 T
  B := Icc (-R-1) (R+1)
  mT := measurableSet_Ioc
  mB := measurableSet_Icc
  fT := by rw [show clockMeasure = Unified.Theory11.clock from rfl,clock_Ioc (show (0:ℝ≥0) ≤ T from bot_le)]; simp
  fB := by simp

theorem covers_all_grids (T : ℝ≥0) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∃ S : Strip, ∀ n (hn : 0 < n), CoversActive (markedModel A hn hξ hg hg') S T := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp hA
  refine ⟨commonStrip T R,fun n hn => ⟨Subset.rfl,?_⟩⟩
  intro i he y hy
  have hmem : 1/(n:ℝ)*i.val + (1/(n:ℝ))/2 ∈ A := by
    by_contra nh
    apply he
    exact indicator_of_notMem nh (fun _ : ℝ => (1:ℝ))
  have hh := hR hmem
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hh
  have hl : 1/(n:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (Nat.succ_le_of_lt hn)
  change y ∈ Ico ((i.val:ℝ)*(1/n)) ((i.val:ℝ)*(1/n)+1/n) at hy
  rw [mul_comm] at hh
  change -R-1 ≤ y ∧ y ≤ R+1
  constructor <;> linarith [hy.1,hy.2]

theorem marked_unique_law {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {D : MarkedPRM α Q G} {Z : Λ → Unified.Theory11.Path I} {a : State I}
    (h : Forever M N (fun _ => 0) (fun _ => a) X)
    (g : Forever M D (fun _ => 0) (fun _ => a) Z) : P.map X = Q.map Z := by
  let f := fun ν => flowMap M α (a,ν)
  have mf : Measurable f := (flowMap_measurable M α).comp (measurable_const.prodMk measurable_id)
  calc
    _ = P.map (f ∘ N.N) := Measure.map_congr ((read_zero M a N h).mono fun _ e => funext e)
    _ = Q.map (f ∘ D.N) := by
      rw [← Measure.map_map mf (Measure.measurable_measure.mpr N.eval),
        ← Measure.map_map mf (Measure.measurable_measure.mpr D.eval),SHEClosed.Actual.Law.point_law N D]
    _ = _ := Measure.map_congr ((read_zero M a D g).mono fun _ e => (funext e).symm)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.marked_coeff
#print axioms Unified.Theory12.DC30.marked_coeff
#check Unified.Theory12.DC30.covers_all_grids
#print axioms Unified.Theory12.DC30.covers_all_grids
#check Unified.Theory12.DC30.marked_unique_law
#print axioms Unified.Theory12.DC30.marked_unique_law
