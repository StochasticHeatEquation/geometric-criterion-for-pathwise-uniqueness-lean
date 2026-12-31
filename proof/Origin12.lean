import Rates12
import Unified.Theory09.Coefficient
open MeasureTheory Set Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j : ℝ} {T : ℝ≥0} {D : PathData Ω}
set_option maxHeartbeats 1200000

def acc (u : Unified.Paths.Field Ω) (j : ℝ) (o : Ω) (s : ℝ≥0) :=
  ∫⁻ p, Unified.Clock.power u j o p ∂Unified.Clock.spaceTime s

structure Origin (D : PathData Ω) (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω)
    (a j : ℝ) (T : ℝ≥0) (o : Ω) : Prop where
  horizon : D.T = T
  z : ∀ (s : ℝ≥0), s ≤ T → D.Z o s = anchor a (X s o)
  mass : ∀ (s : ℝ≥0), s ≤ T → D.mass o s = (X s o).mass
  aj : ∀ (s : ℝ≥0), s ≤ T → ENNReal.ofReal (D.Aj o s) = acc u j o s
  sq : ∀ (s : ℝ≥0), s ≤ T → ENNReal.ofReal (D.A₂ o s) = acc u 2 o s

theorem threshold (x : ℝ) (n : ℕ) :
    (n:ℝ≥0∞) < ENNReal.ofReal x ↔ (n:ℝ) < x := by
  rw [← ENNReal.ofReal_natCast]
  by_cases hx : 0 < x
  · exact ENNReal.ofReal_lt_ofReal_iff hx
  simp [ENNReal.ofReal_of_nonpos (not_lt.mp hx),not_lt.mpr ((not_lt.mp hx).trans (Nat.cast_nonneg n))]

theorem levels (o : Ω) (h : Origin D X u a j T o) (s : ℝ≥0) (hs : s ≤ T) (i : ℕ) :
    (D.Z o s < 1 / ((i:ℝ)+1) ∨ (i:ℝ)+1 < max (D.mass o s) (max (D.Aj o s) (D.A₂ o s))) ↔
    (((i+1:ℕ):ℝ) < ((X s o).mass:ℝ) ∨ anchor a (X s o) < 1/((i+1:ℕ):ℝ) ∨
      ((i+1:ℕ):ℝ≥0∞) < acc u j o s ∨ ((i+1:ℕ):ℝ≥0∞) < acc u 2 o s) := by
  rw [h.z s hs,h.mass s hs,← h.aj s hs,← h.sq s hs,threshold,threshold,
    lt_max_iff,lt_max_iff]
  push_cast
  tauto

def capped (D : PathData Ω) (i : ℕ) (t : ℝ≥0) (o : Ω) : ℝ≥0 :=
  min t ⟨stop D i o,by unfold stop; exact (clock_bounds D.hT _ _ _ _ i).1⟩

theorem sublevel (o : Ω) (h : Origin D X u a j T o) (hu : Unified.Paths.PredictableField F.predictable u)
    (hj : 0 ≤ j) (i : ℕ) (t r : ℝ≥0) :
    shapeStop X u a j (i+1) T t o < ↑r ↔ capped D i t o < r := by
  erw [shapeStop_lt hu hj, capped, min_lt_iff]
  apply or_congr Iff.rfl
  change _ ↔ stop D i o < (r:ℝ)
  unfold stop commonClock
  rw [csInf_lt_iff _ ⟨D.T,mem_insert _ _⟩]
  · constructor
    · rintro (hr|⟨s,sr,e⟩)
      · exact ⟨D.T,mem_insert _ _,by rw [h.horizon];exact hr⟩
      by_cases st : s ≤ T
      · exact ⟨s,Or.inr ⟨⟨s.2,by rw [h.horizon];exact st⟩,(levels o h s st i).mpr e⟩,sr⟩
      exact ⟨D.T,mem_insert _ _,by rw [h.horizon];exact lt_trans (lt_of_not_ge st) sr⟩
    · rintro ⟨s,(rfl|⟨⟨hs,st⟩,e⟩),sr⟩
      · left;rw [h.horizon] at sr;exact sr
      rw [h.horizon] at st
      exact Or.inr ⟨⟨s,hs⟩,sr,(levels o h ⟨s,hs⟩ st i).mp e⟩
  · refine ⟨0,?_⟩
    rintro s (rfl|hs)
    · exact D.hT
    exact hs.1.1

