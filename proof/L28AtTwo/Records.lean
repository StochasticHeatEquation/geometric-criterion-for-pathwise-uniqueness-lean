import DS5DriverEdit
import G23FixedLaws

/-! Actual continuous projections of the two complete rational records.
The driver is unchanged. Empty indices are handled on the given spaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Group17.StableArray
open G23.JointLaw (WhiteData MarkedData whiteRecord white_unscale cell)
open scoped NNReal ENNReal Classical
namespace DS5.Grid.AtTwoProof
set_option maxHeartbeats 1300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

def clipped (i : WhiteIndex) (h : (whiteRect i).carrier.Nonempty) : Sheet .all := by
  refine ⟨((max i.1 0,max i.2.1 0),i.2.2),le_max_right _ _,?_,?_,fun _ _ => mem_univ _⟩
  · obtain ⟨p,hp⟩ := h
    have ht : ((i.1:ℝ).toNNReal:ℝ) < ((i.2.1:ℝ).toNNReal:ℝ) :=
      lt_of_lt_of_le hp.1.1 hp.1.2
    have hr : ((max i.1 0 : ℚ):ℝ) < ((max i.2.1 0 : ℚ):ℝ) := by
      simpa only [Rat.cast_max,Rat.cast_zero,Real.coe_toNNReal'] using ht
    exact_mod_cast hr
  · obtain ⟨p,hp⟩ := h
    have hx : (i.2.2.1:ℝ) < i.2.2.2 := lt_of_lt_of_le hp.2.1 hp.2.2
    exact_mod_cast hx

private theorem noise_ext {A B : NoiseSet} (he : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  congr

theorem clipped_rect (i : WhiteIndex) (h : (whiteRect i).carrier.Nonempty) :
    (cell (clipped i h)).rectangle (startQ (clipped i h).val) (stopQ (clipped i h).val) =
      whiteRect i := by
  apply noise_ext
  simp only [SpatialCell.rectangle,cell,clipped,startQ,stopQ,whiteRect,
    Rat.cast_max,Rat.cast_zero,Real.coe_toNNReal',max_self,max_assoc]

/-- G23 stores the Gaussian driver multiplied by √2, whereas whiteCode
records the value of the original white noise. -/
def whiteProject (z : WhiteData) (i : WhiteIndex) : ℝ :=
  if h : (whiteRect i).carrier.Nonempty then z (clipped i h) / Real.sqrt 2 else 0

theorem continuous_whiteProject : Continuous whiteProject := by
  apply continuous_pi
  intro i
  by_cases h : (whiteRect i).carrier.Nonempty
  · simp only [whiteProject,dite_eq_left h]
    exact (continuous_apply _).div_const _
  · simp only [whiteProject,dite_eq_right h]
    exact continuous_const

theorem whiteProject_ae (W : WhiteNoise P F) :
    whiteCode W =ᵐ[P] whiteProject ∘ whiteRecord W := by
  have each (i : WhiteIndex) : ∀ᵐ w ∂P, whiteCode W w i = whiteProject (whiteRecord W w) i := by
    by_cases h : (whiteRect i).carrier.Nonempty
    · exact ae_of_all _ fun w => by
        rw [whiteCode,whiteProject,dite_eq_left h,white_unscale,clipped_rect]
    · have he := not_nonempty_iff_eq_empty.mp h
      have h0 := W.value_union_ae (whiteRect i) (whiteRect i) (whiteRect i)
        (by simp [he]) (by simp [he])
      filter_upwards [h0] with w hw
      simp only [whiteCode,whiteProject,dite_eq_right h]
      linarith
  filter_upwards [ae_all_iff.mpr each] with w hw
  exact funext hw

def lower (i : JumpIndex) : Q3 := (0,-(i.1:ℚ),((i.1:ℚ)+1)⁻¹)

def upper (i : JumpIndex) : Q3 :=
  (min (i.1:ℚ) i.2.1,min (i.1:ℚ) i.2.2.1,min (i.1:ℚ) i.2.2.2)

theorem jump_rect (j : Stable.Index) (i : JumpIndex) :
    (jumpCell j i).carrier = rect (lower i) (upper i) := by
  rcases i with ⟨n,t,x,z⟩
  rw [jumpCell_carrier]
  simp only [rect,lower,upper,Rat.cast_min,Rat.cast_zero,Rat.cast_neg,Rat.cast_natCast,
    Rat.cast_inv,Rat.cast_add,Rat.cast_one]

def address (i : JumpIndex) (h : (rect (lower i) (upper i)).Nonempty) : Address .all := by
  refine ⟨(lower i,upper i),?_⟩
  have hz : 0 < (lower i).2.2 := by dsimp [lower]; positivity
  obtain ⟨p,hp⟩ := h
  have h₁ : ((lower i).1:ℝ) < (upper i).1 := lt_of_lt_of_le hp.1.1 hp.1.2
  have h₂ : ((lower i).2.1:ℝ) < (upper i).2.1 := lt_of_lt_of_le hp.2.1.1 hp.2.1.2
  have h₃ : ((lower i).2.2:ℝ) < (upper i).2.2 := lt_of_lt_of_le hp.2.2.1 hp.2.2.2
  refine ⟨le_rfl,hz,by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃,?_⟩
  intro p hp
  exact ⟨mem_univ _,mem_univ _,lt_trans (show (0:ℝ) < ((lower i).2.2:ℝ) by exact_mod_cast hz) hp.2.2.1⟩

/-- The rational count projections keep a strict positive lower mark.
    Empty boxes are represented by the constant zero. -/
def jumpProject (z : MarkedData) (i : JumpIndex) : ℝ :=
  if h : (rect (lower i) (upper i)).Nonempty then z.2 (address i h) else 0

theorem continuous_jumpProject : Continuous jumpProject := by
  apply continuous_pi
  intro i
  by_cases h : (rect (lower i) (upper i)).Nonempty
  · simp only [jumpProject,dite_eq_left h]
    exact (continuous_apply _).comp continuous_snd
  · simp only [jumpProject,dite_eq_right h]
    exact continuous_const

theorem jumpProject_ae {j : Stable.Index} (N : Stable.MarkedPRM j P F) :
    jumpCode N =ᵐ[P] jumpProject ∘ fullArray N .all := by
  have each (i : JumpIndex) : ∀ᵐ w ∂P, jumpCode N w i = jumpProject (fullArray N .all w) i := by
    by_cases h : (rect (lower i) (upper i)).Nonempty
    · have he : (jumpCell j i).carrier = (asWindow j (address i h)).carrier :=
        jump_rect j i
      filter_upwards [N.version (jumpCell j i),N.version (asWindow j (address i h))] with w hw hv
      rw [he] at hw
      have eq : N.count (jumpCell j i) w = N.count (asWindow j (address i h)) w := by
        exact_mod_cast hw.symm.trans hv
      rw [jumpProject,dite_eq_left h]
      exact congrArg (fun n : ℕ => (n:ℝ)) eq
    · have he := (jump_rect j i).trans (not_nonempty_iff_eq_empty.mp h)
      filter_upwards [N.version (jumpCell j i)] with w hw
      rw [he,measure_empty] at hw
      have hz : N.count (jumpCell j i) w = 0 := by exact_mod_cast hw.symm
      simp only [jumpCode,jumpProject,dite_eq_right h,hz,Nat.cast_zero]
  filter_upwards [ae_all_iff.mpr each] with w hw
  exact funext hw

end DS5.Grid.AtTwoProof
