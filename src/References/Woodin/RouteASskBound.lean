import RouteATenCheck
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Internal Definitional.Project InnerModel
universe u
variable {M : Structure.{0}} {𝒞 : OrderedPairConvention}
-- p = [ω,X,e,a,s,x,E], v = [c,R,n,f,g,m,F,k,H,Y].
def Verified (I : 𝒞.Interpretation M) (p : Fin 7 → M.Domain) (v : Fin 10 → M.Domain) : Prop :=
  TenCheck I (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)

theorem ssk_fixed_space (I : 𝒞.Interpretation M) (ex : Extensional M)
    (p : Fin 7 → M.Domain) (space : M.IsFunctionSpace I (p 6) (p 0) (p 1)) :
    Ssk_mem_d I (p 0) (p 1) (p 2) (p 3) (p 2) (p 4) (p 5) ↔
      ∃ v : Fin 10 → M.Domain, Verified I p v := by
  constructor
  · rintro ⟨c,R,sm,xx,n,f,g,nw,sf,hf,hg,X',R',E,m,F,k,mdl,form,sp,H,Y,tab,ky,gy⟩
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sm.1 mdl
    have eq : E = p 6 := ex.eq_of_same_members _ _ (fun z => (sp z).trans (space z).symm)
    exact ⟨fun i => [c,R,n,f,g,m,F,k,H,Y].get i,sm,xx,nw,sf,hf,hg,form,eq ▸ tab,ky,gy⟩
  · rintro ⟨v,sm,xx,nw,sf,hf,hg,form,tab,ky,gy⟩
    exact ⟨v 0,v 1,sm,xx,v 2,v 3,v 4,nw,sf,hf,hg,p 1,v 1,p 6,v 5,v 6,v 7,
      sm.1,form,space,v 8,v 9,tab,ky,gy⟩

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {U : M.Domain} (ut : M.TransitiveSet U) (un : Nonempty {z // M.mem z U})
    (ur : Rd_closed_d U)
local_alias "N" => rt_model_l U un
local_alias "I" => rt_pair_l ut un Z.1 (pair_inside K ur)

/-- The envelope only reads the fixed assignment set E; it emphatically need not
compute that E is its own whole function space. -/
def ReadWithin (p : Fin 7 → M.Domain) (C : M.Domain) : Prop :=
  ∃ v : Fin 10 → M.Domain, (∀ i, M.mem (v i) C) ∧ Verified J p v

theorem ssk_iff_bounded_local
    (p : Fin 7 → N.Domain) (space : (N).IsFunctionSpace I (p 6) (p 0) (p 1))
    (cover : ∀ B : List M.Domain, (∀ y ∈ B, M.mem y U) →
      ∃ C, M.mem C U ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧ ∀ y ∈ B, M.mem y C) :
    Ssk_mem_d I (p 0) (p 1) (p 2) (p 3) (p 2) (p 4) (p 5) ↔
      ∃ C, M.mem C U ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧
        (∀ i, M.mem (p i).val C) ∧ ReadWithin Z (fun i => (p i).val) C := by
  rw [ssk_fixed_space I (rt_model_ext_l Z.1 ut un) p space]
  have absol (v : Fin 10 → N.Domain) :
    Verified I p v ↔ Verified J (fun i => (p i).val) (fun i => (v i).val) :=
    ten_check_absolute Z ut un ur (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
  constructor
  · rintro ⟨v,hv⟩
    let P := List.ofFn (fun i => (p i).val)
    let V := List.ofFn (fun i => (v i).val)
    have inU : ∀ y ∈ P ++ V, M.mem y U := by
      intro y hy
      rcases List.mem_append.mp hy with hp|h
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
        exact (p i).property
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact (v i).property
    obtain ⟨C,cu,tC,rC,all⟩ := cover (P ++ V) inU
    exact ⟨C,cu,tC,rC,fun i => all _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)),
      fun i => (v i).val,fun i => all _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)),
      (absol v).mp hv⟩
  · rintro ⟨C,cu,_,_,_,v,vc,hv⟩
    let v' (i : Fin 10) : N.Domain := ⟨v i,ut C cu _ (vc i)⟩
    exact ⟨v',(absol v').mpr hv⟩

#print axioms ssk_fixed_space
#print axioms ssk_iff_bounded_local
end UltimateL.RouteA
