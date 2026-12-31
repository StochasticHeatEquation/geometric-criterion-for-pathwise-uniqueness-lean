import G04LossSelect

noncomputable section
namespace L18Link19.Direct.CatalogLoss
open Joint104 Joint104.Literal Joint104.Literal.Fixed
open SHEUnified.Group24
set_option maxRecDepth 8192
set_option maxHeartbeats 220000
set_option exponentiation.threshold 1024

def YoungSound : Prop := ∀ {i j : ℕ} {t a : I} {T : ℝ},
  Mem t T → Power.young i j t = some (some a) →
  0 < T ∧ ∃ x : ℝ, PowersFull.Y T (PowersFull.exponentAt i ((j:ℝ)/1000)) = (x:EReal) ∧ Mem a x

def LossSound : Prop := ∀ {i l u : ℕ} {t a : I} {T : ℝ},
  Mem t T → Power.loss i l u t = some (some a) →
  0 < T ∧
  (PowersFull.L i T ((l:ℝ)/1000) ((u:ℝ)/1000) ≠ ⊤) ∧
  (PowersFull.L i T ((l:ℝ)/1000) ((u:ℝ)/1000) ≠ ⊥) ∧
  Mem a (PowersFull.L i T ((l:ℝ)/1000) ((u:ℝ)/1000)).toReal ∧
  (PowersFull.L i T ((l:ℝ)/1000) ((u:ℝ)/1000)).toReal < 10^5

theorem loss_sound_from_young (H : YoungSound) : LossSound := by
  intro i l u t a T ht ha
  obtain ⟨v,w,hv,hw,hc,rfl⟩ := loss_selection ha
  obtain ⟨hT,x,hx,hvm⟩ := H ht hv
  obtain ⟨_,y,hy,hwm⟩ := H ht hw
  have hM := TangentProof.max_mem hvm hwm
  have hL : PowersFull.L i T ((l:ℝ)/1000) ((u:ℝ)/1000) = ((max x y : ℝ) : EReal) := by
    rw [PowersFull.L,hx,hy,PowersFull.lift_max]
  rw [hL,EReal.toReal_coe]
  refine ⟨hT,EReal.coe_ne_top _,EReal.coe_ne_bot _,hM,?_⟩
  refine lt_of_le_of_lt hM.2 ?_
  change (((Entropy.upper v w).hi:ℤ):ℝ)/2^224 < 10^5
  rw [div_lt_iff₀ (by positivity)]
  have hc' : ((Entropy.upper v w).hi:ℝ) < (100000:ℝ)*(2:ℝ)^224 := by
    unfold S at hc
    exact_mod_cast hc
  norm_num at hc' ⊢
  exact hc'

theorem finite_one (H : LossSound) {l u : ℕ} {t a : I} {T : ℝ}
    (ht : Mem t T) (ha : Power.loss 1 l u t = some (some a)) :
    0 < T ∧ L29Rows.finite T ((l:ℝ)/1000) ((u:ℝ)/1000) ∧
    Mem a (L29Rows.cost T ((l:ℝ)/1000) ((u:ℝ)/1000)) := by
  obtain ⟨hT,htop,_,hm,hc⟩ := H ht ha
  exact ⟨hT,⟨htop,hc⟩,hm⟩

#print axioms loss_sound_from_young
#print axioms finite_one
end L18Link19.Direct.CatalogLoss
end
