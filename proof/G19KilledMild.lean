import G19KilledPredictable
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Killed
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C : Set Ω} {Θ : Ω → Ω}

abbrev Start (Ω : Type*) := Ω → FiniteMeasure ℝ
abbrev H (t T : ℝ≥0) := Lp ℝ 2 (strip t T)
abbrev Integral (Ω : Type*) (E : Type*) := (Ω → Plane → E) → Ω → E

/-- The deterministic propagator may include a finite deterministic sequence
of domain enlargements. The seed includes restriction to the initial domain.
massKernel is the same propagator tested against one up to the indicated time.
Both integrals are on the original common basis. -/
structure Dynamics (Ω : Type v) (t T : ℝ≥0) where
  seed : FiniteMeasure ℝ → Plane → ℝ
  massSeed : ℝ≥0 → FiniteMeasure ℝ → ℝ
  seed_zero : ∀ p, seed 0 p = 0
  mass_zero : ∀ s, massSeed s 0 = 0
  kernel : Plane → H t T
  massKernel : ℝ≥0 → Plane → ℝ
  vector : Integral Ω (H t T)
  scalar : Integral Ω ℝ

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

def drive (K : Plane → E) (b u : Field Ω) (w : Ω) (p : Plane) :=
  (read b w p * read u w p) • K p

def equalOn (P : Measure Ω) (t T : ℝ≥0) (f g : Ω → Plane → E) : Prop :=
  ∀ᵐ w ∂P, f w =ᵐ[strip t T] g w

def Respects (P : Measure Ω) (t T : ℝ≥0) (I : Integral Ω E) : Prop :=
  ∀ f g, equalOn P t T f g → I f =ᵐ[P] I g

def pull (C : Set Ω) (Θ : Ω → Ω) (f : Ω → Plane → E) : Ω → Plane → E :=
  C.indicator (fun w => f (Θ w))

/-- Specialization of restricted-future-integral to drives against one
deterministic kernel. It contains no assertion about two solutions. -/
def Restricts (P : Measure Ω) (F : Filtration ℝ≥0 m) (C : Set Ω) (Θ : Ω → Ω)
    (t T : ℝ≥0) (K : Plane → E) (I : Integral Ω E) (b : Field Ω) : Prop :=
  ∀ u : Field Ω, good P F t T u →
    I (pull C Θ (drive K b u)) =ᵐ[P] C.indicator (fun w => I (drive K b u) (Θ w))

def sameMultiplier (P : Measure Ω) (C : Set Ω) (Θ : Ω → Ω)
    (t T : ℝ≥0) (b d : Field Ω) : Prop :=
  ∀ᵐ w ∂P.restrict C, read b (Θ w) =ᵐ[strip t T] read d w

theorem sameMultiplier_prod {b d : Field Ω}
    (he : ∀ᵐ z ∂(P.restrict C).prod (strip t T), read b (Θ z.1) z.2 = read d z.1 z.2) :
    sameMultiplier P C Θ t T b d :=
  Measure.ae_ae_of_ae_prod he

theorem drive_star {b d : Field Ω}
    (hc : MeasurableSet C) (he : sameMultiplier P C Θ t T b d)
    (K : Plane → E) (u : Field Ω) :
    equalOn P t T (drive K d (star t T C Θ u)) (pull C Θ (drive K b u)) := by
  filter_upwards [(ae_restrict_iff' hc).mp he] with w hw
  by_cases a : w ∈ C
  · filter_upwards [hw a,read_star (t:=t) (T:=T) (C:=C) (Θ:=Θ) u w] with p hp hr
    rw [indicator_of_mem a] at hr
    rw [pull,indicator_of_mem a,drive,drive,hr,hp]
  filter_upwards [read_star (t:=t) (T:=T) (C:=C) (Θ:=Θ) u w] with p hr
  rw [indicator_of_notMem a] at hr
  simp only [pull,indicator_of_notMem a,drive,hr,Pi.zero_apply,mul_zero,zero_smul]

def Mild (D : Dynamics Ω t T) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (μ : Start Ω) (b u : Field Ω) (Y : Process Ω) : Prop :=
  good P F t T u ∧
  (∀ᵐ w ∂P, ∀ᵐ p ∂strip t T,
    read u w p = D.seed (μ w) p + (D.vector (drive D.kernel b u) w) p) ∧
  ∀ s ∈ Icc t T, ∀ᵐ w ∂P,
    Y s w = D.massSeed s (μ w) + D.scalar (drive (D.massKernel s) b u) w

structure Consistent (D : Dynamics Ω t T) (P : Measure Ω) : Prop where
  vector : Respects P t T D.vector
  scalar : Respects P t T D.scalar

structure Future (D : Dynamics Ω t T) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (C : Set Ω) (Θ : Ω → Ω) (b : Field Ω) : Prop where
  vector : Restricts P F C Θ t T D.kernel D.vector b
  scalar : ∀ s ∈ Icc t T, Restricts P F C Θ t T (D.massKernel s) D.scalar b

def cutMass (C : Set Ω) (Θ : Ω → Ω) (Y : Process Ω) : Process Ω :=
  fun s => C.indicator (fun w => Y s (Θ w))

theorem mild_star {D : Dynamics Ω t T} (co : Consistent D P)
    (tr : Transport P C Θ) (hc : MeasurableSet[F t] C) (ha : causal F C Θ t T)
    {μ ν : Start Ω} {b d u : Field Ω} {Y : Process Ω}
    (fut : Future D P F C Θ b) (hμ : ∀ᵐ w ∂P.restrict C, μ (Θ w) = ν w)
    (hb : sameMultiplier P C Θ t T b d) (sol : Mild D P F μ b u Y) :
    Mild D P F (C.indicator ν) d (star t T C Θ u) (cutMass C Θ Y) := by
  have mc := F.le t _ hc
  have init := (ae_restrict_iff' mc).mp hμ
  refine ⟨star_good tr hc ha sol.1,?_,?_⟩
  · have eq := (co.vector _ _ (drive_star mc hb D.kernel u)).trans (fut.vector u sol.1)
    have src := tr.pull (p := fun w => ∀ᵐ p ∂strip t T,
        read u w p = D.seed (μ w) p + (D.vector (drive D.kernel b u) w) p) sol.2.1
    filter_upwards [eq,init,(ae_restrict_iff' mc).mp src] with w hw hi hs
    have r := read_star (t:=t) (T:=T) (C:=C) (Θ:=Θ) u w
    by_cases a : w ∈ C
    · rw [indicator_of_mem a] at r hw
      filter_upwards [r,hs a] with p e h
      rw [e,hw,indicator_of_mem a,← hi a]
      exact h
    rw [indicator_of_notMem a] at r hw
    have zero : ⇑(0 : H t T) =ᵐ[strip t T] 0 := Lp.coeFn_zero ℝ 2 (strip t T)
    filter_upwards [r,zero] with p e hz
    rw [e,hw,indicator_of_notMem a,D.seed_zero,hz,zero_add]
  intro s hs
  have eq := (co.scalar _ _ (drive_star mc hb (D.massKernel s) u)).trans
    (fut.scalar s hs u sol.1)
  have src := tr.pull (p := fun w =>
    Y s w = D.massSeed s (μ w) + D.scalar (drive (D.massKernel s) b u) w) (sol.2.2 s hs)
  filter_upwards [eq,init,(ae_restrict_iff' mc).mp src] with w hw hi h
  unfold cutMass
  rw [hw]
  by_cases a : w ∈ C
  · simp only [indicator_of_mem a,← hi a]
    exact h a
  simp only [indicator_of_notMem a,D.mass_zero,zero_add]

end SHEUnified.Group19.Killed
end

#check @SHEUnified.Group19.Killed.drive_star
#print axioms SHEUnified.Group19.Killed.drive_star
#check @SHEUnified.Group19.Killed.sameMultiplier_prod
#print axioms SHEUnified.Group19.Killed.sameMultiplier_prod
#check @SHEUnified.Group19.Killed.mild_star
#print axioms SHEUnified.Group19.Killed.mild_star
