import RouteASskBound

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Internal Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {U T : M.Domain} (ut : M.TransitiveSet U) (un : Nonempty {z // M.mem z U})
  (ur : Rd_closed_d U) (tt : M.TransitiveSet T) (tn : Nonempty {z // M.mem z T})
  (tr : Rd_closed_d T)
local_alias "U₀" => rt_model_l U un
local_alias "T₀" => rt_model_l T tn
local_alias "I" => rt_pair_l ut un Z.1 (pair_inside K ur)
local_alias "Jₜ" => rt_pair_l tt tn Z.1 (pair_inside K tr)

/-- C/D range over the *paired* source and target cells of one collapse.
The map only goes from the transitive collapse back to its source hull in U.
No inverse is demanded on all of U and no choice of ten global witnesses
is assumed.  The sole logic input is agreement on the single finite
cell-restricted existential certificate formula. -/
theorem collapse_ssk_fixed
    (lift : T₀.Domain → U₀.Domain) (p : Fin 7 → T₀.Domain)
    (spaceU : U₀.IsFunctionSpace I (lift (p 6)) (lift (p 0)) (lift (p 1)))
    (spaceT : T₀.IsFunctionSpace Jₜ (p 6) (p 0) (p 1))
    (Cell : M.Domain → M.Domain → Prop)
    (bounds : ∀ C D, Cell C D → M.MemberSubset C U ∧ M.MemberSubset D T)
    (oldCover : ∀ v : Fin 10 → U₀.Domain, ∃ C D, Cell C D ∧
        (∀ j, M.mem (lift (p j)).val C ∧ M.mem (p j).val D) ∧ ∀ i, M.mem (v i).val C)
    (newCover : ∀ v : Fin 10 → T₀.Domain, ∃ C D, Cell C D ∧
        (∀ j, M.mem (lift (p j)).val C ∧ M.mem (p j).val D) ∧ ∀ i, M.mem (v i).val D)
    (atCell : ∀ C D, Cell C D → (∀ j, M.mem (lift (p j)).val C ∧ M.mem (p j).val D) →
       (ReadWithin Z (fun j => (lift (p j)).val) C ↔ ReadWithin Z (fun j => (p j).val) D)) :
    Ssk_mem_d I (lift (p 0)) (lift (p 1)) (lift (p 2)) (lift (p 3)) (lift (p 2))
        (lift (p 4)) (lift (p 5)) ↔
    Ssk_mem_d Jₜ (p 0) (p 1) (p 2) (p 3) (p 2) (p 4) (p 5) := by
  rw [ssk_fixed_space I (rt_model_ext_l Z.1 ut un) (fun j => lift (p j)) spaceU,
    ssk_fixed_space Jₜ (rt_model_ext_l Z.1 tt tn) p spaceT]
  have old (v : Fin 10 → U₀.Domain) :
      Verified I (fun j => lift (p j)) v ↔ Verified J (fun j => (lift (p j)).val) (fun j => (v j).val) :=
    ten_check_absolute Z ut un ur _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have new' (v : Fin 10 → T₀.Domain) :
      Verified Jₜ p v ↔ Verified J (fun j => (p j).val) (fun j => (v j).val) :=
    ten_check_absolute Z tt tn tr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · rintro ⟨v,vv⟩
    obtain ⟨C,D,cell,inCD,vc⟩ := oldCover v
    obtain ⟨w,wd,ok⟩ := (atCell C D cell inCD).mp ⟨_,vc,(old v).mp vv⟩
    let w' (i : Fin 10) : T₀.Domain := ⟨w i,(bounds C D cell).2 _ (wd i)⟩
    exact ⟨w',(new' w').mpr ok⟩
  · rintro ⟨v,vv⟩
    obtain ⟨C,D,cell,inCD,vd⟩ := newCover v
    obtain ⟨w,wc,ok⟩ := (atCell C D cell inCD).mpr ⟨_,vd,(new' v).mp vv⟩
    let w' (i : Fin 10) : U₀.Domain := ⟨w i,(bounds C D cell).1 _ (wc i)⟩
    exact ⟨w',(old w').mpr ok⟩

/-- Pointwise preservation of native Ssk, including the reverse direction
for arbitrary competitors, suffices for the literal original Od_local. -/
theorem collapse_unique_native {A B : Type _} (lift : A → B)
    (inj : Function.Injective lift) (src : B → Prop) (dst : A → Prop) (x : A)
    (xhit : src (lift x) → dst x) (reflectHit : ∀ y, dst y → src (lift y))
    (old : src (lift x) ∧ ∀ u, src u → u = lift x) :
    dst x ∧ ∀ y, dst y → y = x :=
  ⟨xhit old.1,fun y hy => inj (old.2 _ (reflectHit y hy))⟩

#print axioms collapse_ssk_fixed
#print axioms collapse_unique_native
end UltimateL.RouteA
