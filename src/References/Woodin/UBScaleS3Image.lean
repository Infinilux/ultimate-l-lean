import UBScaleS3RootTree
import YesMetaZFC.Model.Forcing.Ground.QueryTree
/-! Exact forcing-image preservation for the fixed seven-slot S3 root.
Adapted from native QueryTree.image_qs_* with no extra truth oracle. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
section Root
variable {M : Structure.{u}} {N : Structure.{v}} (j : M.Domain → N.Domain) (inj : Function.Injective j)
  (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
include inj full
theorem image_s3_check_l {φ : Formula 1 7} (hc : φ.FreeClosed) {X Q T ω a b τ p : M.Domain} :
    S3_check_d φ X Q T ω a b τ p ↔ S3_check_d φ (j X) (j Q) (j T) (j ω) (j a) (j b) (j τ) (j p) := by
  let ρ : Env M 8 := ⟨fun i => [X,Q,T,ω,a,b,τ,p].get i,fun _ => X⟩
  let ψ : Formula 1 8 := s3_check_m φ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have tr : Formula.satisfies ρ ψ ↔ Formula.satisfies (image_env_l j ρ) ψ := delta0_image_l j inj full (s3_check_delta_l ..) ρ
  exact tr.trans (s3_check_sat_l hc (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7))

theorem image_s3_at_l (hM : M.Models KP) (hN : Extensional N) {φ : Formula 1 7} (hc : φ.FreeClosed) 
    {X Q T ω a n e f v w : M.Domain} :
    S3_at_d φ X Q T ω a n e f v w ↔
      S3_at_d φ (j X) (j Q) (j T) (j ω) (j a) (j n) (j e) (j f) (j v) (j w) := by
  have edge := image_entry_iff_l j inj full (KP.exists_pair hM) hN
  have member {a b : M.Domain} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  have value {F i : M.Domain} {y : N.Domain} (iy : Rd_entry_d (j i) y (j F)) : ∃ z, Rd_entry_d i z F ∧ j z = y := by
    obtain_dep ⟨p,pair,hp⟩ := iy
    obtain ⟨p₀,hp₀,rfl⟩ := (full F p).mp hp
    obtain_dep ⟨i₀,z,pair₀,eq,yz⟩ := image_kpair_pull_l hM hN j inj full pair
    exact ⟨z,inj eq ▸ (⟨p₀,pair₀,hp₀⟩ : Rd_entry_d i₀ z F),yz⟩
  have empty o : (∀ y, ¬ M.mem y o) ↔ ∀ y, ¬ N.mem y (j o) :=
    ⟨fun h y hy => ((full o y).mp hy).elim fun z hz => h z hz.1,
      fun h y hy => h (j y) (member.mpr hy)⟩
  constructor
  · intro check o i k p b τ ho hi hk hz oi ok ib kτ op
    obtain ⟨o₀,ho₀,rfl⟩ := (full n o).mp ho
    obtain ⟨i₀,hi₀,rfl⟩ := (full n i).mp hi
    obtain ⟨k₀,hk₀,rfl⟩ := (full n k).mp hk
    obtain ⟨p₀,op₀,rfl⟩ := value op
    obtain ⟨b₀,ib₀,rfl⟩ := value ib
    obtain ⟨τ₀,kτ₀,rfl⟩ := value kτ
    exact (image_s3_check_l j inj full hc).mp (check o₀ i₀ k₀ p₀ b₀ τ₀ ho₀ hi₀ hk₀ ((empty o₀).mpr hz)
      ((edge o₀ i₀ v).mpr oi) ((edge o₀ k₀ w).mpr ok) ib₀ kτ₀ op₀)
  · intro check o i k p b τ ho hi hk hz oi ok ib kτ op
    exact (image_s3_check_l j inj full hc).mpr (check (j o) (j i) (j k) (j p) (j b) (j τ)
      (member.mpr ho) (member.mpr hi) (member.mpr hk) ((empty o).mp hz)
      ((edge o i v).mp oi) ((edge o k w).mp ok) ((edge i b e).mp ib) ((edge k τ e).mp kτ) ((edge o p f).mp op))

end Root
section Tree
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (j : M.Domain → N.Domain) (inj : Function.Injective j)
  (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN inj full
theorem image_s3_tree_l {φ : Formula 1 7} (hc : φ.FreeClosed) 
    {ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S a₀ S' : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (j ω))
    {base : Nr_tree_d hM ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S}
    (tree : S3_tree_d hM φ base a₀ S') :
    S3_tree_d hN φ (image_nr_tree_l hM hN j inj full hw hw' base) (j a₀) (j S') := by
  refine ⟨image_tree_l j inj full tree.tree,fun q => ?_⟩
  constructor
  · intro hq
    obtain ⟨q₀,hq₀,rfl⟩ := (full S' q).mp hq
    obtain_dep ⟨old,n,x,h,t,z,s,u,v,w,e,f,hn,fq,cols,se,sf,check⟩ := (tree.nodes q₀).mp hq₀
    have fq := fn0_function_l (ZF.modelsKP hM) fq
    obtain_dep ⟨_,_,fs,_,_,_⟩ := cols.functions_l hM base.letters fq
    exact_pack ⟨(image_member_l j inj full).mpr old,j n,j x,j h,j t,j z,j s,j u,j v,j w,j e,j f,
      (image_member_l j inj full).mpr hn,fn0_of_function_l (ZF.modelsKP hN) (image_function_l j inj full fq),
      image_nr_cols_l hM hN j inj full base.letters fq cols,image_fseq_recode_l hM hN j inj full base.enumeration fs se,
      image_fseq_recode_l hM hN j inj full base.conditions fs sf,(image_s3_at_l j inj full (ZF.modelsKP hM) hN.1 hc).mp check⟩
  · rintro ⟨old,n,x,h,t,z,s,u,v,w,e,f,_,fq,cols,se,sf,check⟩
    obtain ⟨q₀,hq₀,rfl⟩ := (full S q).mp old
    obtain_dep ⟨m,x₀,h₀,t₀,z₀,s₀,u₀,v₀,w₀,e₀,f₀,hm,fq₀,cols₀,_,se₀,sf₀,_⟩ := (base.nodes q₀).mp hq₀
    have fq₀ := fn0_function_l (ZF.modelsKP hM) fq₀
    have eqn := fq.domain_eq_l hN.1 (fn0_of_function_l (ZF.modelsKP hN) (image_function_l j inj full fq₀))
    subst n
    obtain_dep ⟨ex,eh,et,ez,es,eu,ev,ew⟩ := (image_nr_cols_l hM hN j inj full base.letters fq₀ cols₀).unique_l hN cols
    subst x h t z s u v w
    obtain_dep ⟨_,_,fs₀,_,_,_⟩ := cols₀.functions_l hM base.letters fq₀
    have ee := (image_fseq_recode_l hM hN j inj full base.enumeration fs₀ se₀).unique_l J hN.1 se
    subst e
    have ef := (image_fseq_recode_l hM hN j inj full base.conditions fs₀ sf₀).unique_l J hN.1 sf
    subst f
    exact (image_member_l j inj full).mpr ((tree.nodes q₀).mpr ⟨hq₀,m,x₀,h₀,t₀,z₀,s₀,u₀,v₀,w₀,e₀,f₀,hm,
      fn0_of_function_l (ZF.modelsKP hM) fq₀,cols₀,se₀,sf₀,(image_s3_at_l j inj full (ZF.modelsKP hM) hN.1 hc).mpr check⟩)


end Tree
#print axioms image_s3_check_l
#print axioms image_s3_at_l
#print axioms image_s3_tree_l
end UltimateL.HODSeat.UBScaleSource
