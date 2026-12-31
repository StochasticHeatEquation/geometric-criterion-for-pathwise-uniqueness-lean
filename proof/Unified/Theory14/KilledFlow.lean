import Unified.Theory14.KilledMass

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed

variable {D : Finset ℤ} {L : Model D} {b : ℝ → ℝ} {s t r : ℝ} {x y : ℝ → Grid D}

def start (a : Grid D) : Grid D := fun i => max (a i) 0

theorem start_pos (a : Grid D) : 0 ≤ start a := fun _ => le_max_right _ _

theorem start_eq {a : Grid D} (ha : 0 ≤ a) : start a = a :=
  funext fun i => max_eq_left (ha i)

theorem start_dist (a c : Grid D) : dist (start a) (start c) ≤ dist a c := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul (a i) (c i)
  simpa only [start,id,NNReal.coe_one,one_mul] using
    h.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist a c i) (by simp))

variable (L)

/-- Negative input coordinates are projected once, solely to define a map
on the whole ambient space. Nonnegative data are unchanged. -/
def branch (a : Grid D) (T : ℝ≥0) : ℝ → Grid D :=
  (exists_power L (show (0 : ℝ) ≤ T from T.coe_nonneg) (start_pos a)).choose

theorem branch_data (a : Grid D) (T : ℝ≥0) :
    branch L a T 0 = start a ∧ segment L (power L) 0 T (branch L a T) :=
  (exists_power L (show (0 : ℝ) ≤ T from T.coe_nonneg) (start_pos a)).choose_spec

def orbit (a : Grid D) (t : ℝ) := branch L a t.toNNReal t

theorem orbit_zero (a : Grid D) : orbit L a 0 = start a :=
  (branch_data L a _).1

theorem agreement (a : Grid D) (T : ℝ≥0) :
    EqOn (orbit L a) (branch L a T) (Icc 0 (T : ℝ)) := by
  intro r hr
  obtain ⟨hx,hf⟩ := branch_data L a r.toNNReal
  obtain ⟨hy,hg⟩ := branch_data L a T
  have he := Real.coe_toNNReal r hr.1
  exact hf.unique (hg.restrict le_rfl (he.le.trans hr.2)) (power_mono L)
    (hx.trans hy.symm) ⟨hr.1,he.ge⟩

theorem solves (a : Grid D) (T : ℝ≥0) : segment L (power L) 0 T (orbit L a) := by
  intro u hu i
  rw [agreement L a T hu]
  exact ((branch_data L a T).2 u hu i).congr_of_mem
    (fun r hr => congrFun (agreement L a T hr) i) hu

def evolve (t : ℝ≥0) (a : Grid D) := orbit L a t

theorem evolve_zero {a : Grid D} (ha : 0 ≤ a) : evolve L 0 a = a :=
  (orbit_zero L a).trans (start_eq ha)

theorem evolve_pos (t : ℝ≥0) (a : Grid D) : 0 ≤ evolve L t a :=
  (solves L a t).pos (power_mono L) (power_zero L)
    (by rw [orbit_zero]; exact start_pos _) ⟨t.coe_nonneg,le_rfl⟩

theorem evolve_order (t : ℝ≥0) : Monotone (evolve L t) := by
  intro a c h
  apply (solves L a t).order (solves L c t) (power_mono L) _ ⟨t.coe_nonneg,le_rfl⟩
  rw [orbit_zero,orbit_zero]
  exact fun i => max_le_max (h i) le_rfl

theorem evolve_lip (t : ℝ≥0) : LipschitzWith 1 (evolve L t) := by
  refine LipschitzWith.of_dist_le_mul fun a c => ?_
  rw [NNReal.coe_one,one_mul]
  apply le_trans ((solves L a t).contraction (solves L c t) (power_mono L) ⟨t.coe_nonneg,le_rfl⟩)
  rw [orbit_zero,orbit_zero]
  exact start_dist _ _

theorem evolve_mass (t : ℝ≥0) {a : Grid D} (ha : 0 ≤ a) :
    ∑ i, evolve L t a i ≤ ∑ i, a i := by
  have hp (u : ℝ) (hu : u ∈ Icc 0 (t : ℝ)) : 0 ≤ orbit L a u :=
    (solves L a t).pos (power_mono L) (power_zero L)
      (by rw [orbit_zero]; exact start_pos _) hu
  have h := (solves L a t).decreasing (power_nonneg L) hp (left_mem_Icc.mpr t.coe_nonneg)
    (right_mem_Icc.mpr t.coe_nonneg) t.coe_nonneg
  simpa only [evolve,orbit_zero,start_eq ha] using h

theorem evolve_cont (a : Grid D) : Continuous (fun t => evolve L t a) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T : ℝ≥0 := t + 1
  have ht : t < T := lt_add_one _
  have h := (solves L a T).cont.comp (f := NNReal.toReal)
    (NNReal.continuous_coe.continuousOn (s := Iio T))
    (fun u hu => ⟨u.coe_nonneg,NNReal.coe_le_coe.mpr (le_of_lt hu)⟩)
  exact h.continuousAt (Iio_mem_nhds ht)

theorem evolve_joint : Continuous (Function.uncurry (evolve L)) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 (evolve_lip L) (evolve_cont L)

theorem evolve_add (s t : ℝ≥0) (a : Grid D) :
    evolve L (s+t) a = evolve L t (evolve L s a) := by
  let y (r : ℝ) := orbit L a (r+s)
  have hy : segment L (power L) 0 t y := by
    intro r hr i
    have hm : MapsTo (fun v : ℝ => v + s) (Icc 0 (t : ℝ)) (Icc 0 ((s+t : ℝ≥0) : ℝ)) := by
      intro v hv
      simp only [mem_Icc,NNReal.coe_add]
      exact ⟨add_nonneg hv.1 s.coe_nonneg,(add_le_add_left hv.2 _).trans_eq (add_comm _ _)⟩
    have h := ((solves L a (s+t)) _ (hm hr) i).comp r
      ((hasDerivWithinAt_id (s := Icc 0 (t : ℝ)) (x := r)).add_const (s : ℝ)) hm
    simpa only [mul_one,Function.comp_def,id,y] using h
  have he : y 0 = orbit L (evolve L s a) 0 := by
    rw [orbit_zero,start_eq (evolve_pos L _ _)]
    simp [y,evolve]
  have h := hy.unique (solves L _ t) (power_mono L) he (right_mem_Icc.mpr t.coe_nonneg)
  simpa only [evolve,NNReal.coe_add,y,add_comm] using h

end Unified.Theory14.Killed
