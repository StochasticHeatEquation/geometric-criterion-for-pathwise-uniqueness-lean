import Unified.Laplace30.OrderFiniteActual
import WhiteUniqueness
import MarkedSites

/-! The terminal law selected on one input agrees at each nonnegative
start with the law read from any other physical solution of the same
system. The local input is needed on the first space only. -/
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Laplace30.DualOrder
set_option maxHeartbeats 480000
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (SiteEquation seed zeroOutside)
open Theory12.DC30 (site_unique_law marked_unique_law)
open Unified.Laplace30.DualOrder.Lattice (coords terminalLaw finiteValue vector_mem)

universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {W : WhiteNoise P F} {V : WhiteNoise Q G} {γ : ℝ} {b : Fixed 2}
    {δ : Stable.Index} {N : Stable.MarkedPRM δ P F} {M : Stable.MarkedPRM δ Q G}
    {B : Fixed δ.val} {a : Admissible δ.val γ} {Y : GridFamily Ω}
    {k : ℕ} {x : Lattice.Vector (domain k)}

theorem vector_extend (k : ℕ) (x : Lattice.Vector (domain k)) :
    vector k (zeroOutside (domain k) x) = x := by
  funext i
  exact dite_eq_left i.property

omit m in
theorem read_cells (k : ℕ) (Z : SiteField Ω (k+2)) (T : ℝ≥0) :
    (fun ω => coords (domain k) (Theory13.DC30.cells Z T ω)) = Z T := by
  funext ω i
  change zeroOutside (domain k) (Z (T : ℝ).toNNReal ω) i.val = Z T ω i
  rw [Real.toNNReal_coe]
  exact dite_eq_left i.property

theorem AllWhite.law (h : AllWhite W b γ Y) (ok : Admissible 2 γ)
    (T : ℝ≥0) (hx : 0 ≤ x) {μ : State} {X J : SiteField Λ (k+2)}
    (e : seed (k+2) μ.toMeasure = x)
    (q : ∀ t : ℝ, 0 ≤ t → SiteEquation V μ.toMeasure t b.ξ γ X J) :
    terminalLaw P (domain k) T (Y k) x = Q.map (X T) := by
  obtain ⟨ρ,Z,I,hρ,z,eq⟩ := h k _ (vector_mem hx)
  rw [vector_extend] at hρ
  have H := site_unique_law (Nat.succ_pos (k+1)) b.pos
    ((by norm_num : (0:ℝ) ≤ 1/2).trans ok.power) ok.sub.le z q (hρ.trans e.symm)
  have mz : Measurable (fun ω t => Z t ω) := by
    exact measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun i =>
      ((z t t.coe_nonneg).adapted i t).mono (F.le t) le_rfl
  have mx : Measurable (fun ω t => X t ω) := by
    exact measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun i =>
      ((q t t.coe_nonneg).adapted i t).mono (G.le t) le_rfl
  unfold terminalLaw
  rw [eq,read_cells]
  have he := congrArg (Measure.map (fun U => U T)) H
  rw [Measure.map_map (measurable_pi_apply T) mz,Measure.map_map (measurable_pi_apply T) mx] at he
  exact he

theorem MarkedGrids.law (h : MarkedGrids N B a Y)
    (T : ℝ≥0) (hx : 0 ≤ x) {X : Λ → Theory11.Path (domain k)}
    (q : Theory11.Forever (jumpModel B a k) M (fun _ => 0) (fun _ => x) X) :
    terminalLaw P (domain k) T (Y k) x = Q.map (fun ω => X ω T) := by
  obtain ⟨Z,z,eq⟩ := h k _ (vector_mem hx)
  rw [vector_extend] at z
  have H := marked_unique_law z q
  have mz : Measurable Z := measurable_pi_iff.mpr fun t => ((z t).adapted t).mono (F.le t) le_rfl
  have mx : Measurable X := measurable_pi_iff.mpr fun t => ((q t).adapted t).mono (G.le t) le_rfl
  unfold terminalLaw
  rw [eq,read_cells]
  have he := congrArg (Measure.map (fun U => U T)) H
  rw [Measure.map_map (measurable_pi_apply T) mz,Measure.map_map (measurable_pi_apply T) mx] at he
  exact he

theorem white_lattice_dual (W : WhiteNoise P F) (b : Fixed 2)
    (ok : Admissible 2 γ) {T : ℝ≥0} (ht : 0 < T) (h : WhiteLocal W b γ T)
    (k : ℕ) :
    ∃ Y, AllWhite W b γ Y ∧
      ∀ f : Lattice.Vector (domain k), 0 ≤ f →
        let H := finiteValue (terminalLaw P (domain k) T (Y k)) (mesh k) f
        ConvexOn ℝ (Ici (0 : Lattice.Vector (domain k))) H ∧
          ∀ x y : Lattice.Vector (domain k), 0 ≤ x → 0 ≤ y → H x * H y ≤ H (x+y) := by
  obtain ⟨Y,y⟩ := all_white_exists W b ok
  exact ⟨Y,y,((y.at T).evolution ok ht (h.dynkin ok ht)).finite ok ht k⟩

theorem marked_lattice_dual (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (ok : Admissible δ.val γ) {T : ℝ≥0} (ht : 0 < T) (h : MarkedLocal N B ok T)
    (k : ℕ) :
    ∃ Y, MarkedGrids N B ok Y ∧
      ∀ f : Lattice.Vector (domain k), 0 ≤ f →
        let H := finiteValue (terminalLaw P (domain k) T (Y k)) (mesh k) f
        ConvexOn ℝ (Ici (0 : Lattice.Vector (domain k))) H ∧
          ∀ x y : Lattice.Vector (domain k), 0 ≤ x → 0 ≤ y → H x * H y ≤ H (x+y) := by
  obtain ⟨Y,y⟩ := marked_grids_exist N B ok
  exact ⟨Y,y,(y.evolution h.dynkin).finite ok ht k⟩

end Unified.Laplace30.DualOrder
